import STM17.Antipodal

/-!
Coverage of the compiled antipodal cell catalog. The enumerator receives
only the 384 corner maps and the possible eight-label color classes.
It reads no precomputed catalog or frontier data.
-/
namespace GodsNumber.STM17.Antipodal

open Geometry CubieEncoding

def axesList : List (Equiv.Perm Axis) :=
  (List.finRange 4).flatMap fun i =>
    ([1,2,3] : List Axis).flatMap fun j =>
      ([2,3] : List Axis).map fun k =>
        Equiv.swap 0 i * Equiv.swap 1 j * Equiv.swap 2 k

theorem axes_complete : ∀ s : Equiv.Perm Axis, s ∈ axesList := by decide +kernel

def frames : List Frame :=
  axesList.flatMap fun a => (List.finRange 16).map fun i => ⟨a, cornerFromIndex i⟩

theorem frame_mem (f : Frame) : f ∈ frames := by
  refine List.mem_flatMap.mpr ⟨f.axes, axes_complete _, ?_⟩
  obtain ⟨i, hi⟩ := cornerIndexEquiv.surjective f.flip
  exact List.mem_map.mpr ⟨i, List.mem_finRange _, Frame.ext rfl hi⟩

def action (f : Frame) : Action where
  forward := Vector.ofFn fun i => cornerToIndex (f.cornerPerm (cornerFromIndex i))
  backward := Vector.ofFn fun i => cornerToIndex (f.cornerPerm.symm (cornerFromIndex i))

def actions : List Action := frames.map action

def subsets : List Colors :=
  ((List.finRange 16).sublistsLen 8).filterMap fun l =>
    if l.contains 15 then none else some (Vector.ofFn fun i => l.contains i)

def catalog : List Nat := enumerate actions subsets

def colors (p : Pattern) : Colors :=
  Vector.ofFn fun i => p.color (cornerFromIndex i)

def partners (p : Pattern) : Partners :=
  Vector.ofFn fun i => cornerToIndex (p.mate (cornerFromIndex i))

private theorem get_fn {α : Type} (f : Label → α) (i : Label) :
    (Vector.ofFn f).get i = f i := by simp [Vector.get]; rfl

private theorem vec_eq {α : Type} {v w : Vector α 16} (h : ∀ i : Label, v.get i = w.get i) :
    v = w := by
  apply Vector.ext
  intro i hi
  exact h ⟨i, hi⟩

private theorem round (c : Corner) : cornerFromIndex (cornerToIndex c) = c :=
  cornerIndexEquiv.apply_symm_apply c

theorem bits_colors (p : Pattern) : bits (colors p) = mask p := by
  simp only [bits, colors, get_fn, mask]
  rfl

theorem bytes_partners (p : Pattern) : bytes (partners p) = matching p := by
  simp only [bytes, partners, get_fn, matching]
  rfl

theorem shift_color (f : Frame) (p : Pattern) :
    shiftColor (action f) (colors p) = colors (relabel f p) := by
  apply vec_eq
  intro i
  simp only [shiftColor, action, colors, get_fn, relabel, round, reference_index_fifteen]

theorem shift_mate (f : Frame) (p : Pattern) :
    shiftMate (action f) (partners p) = partners (relabel f p) := by
  apply vec_eq
  intro i
  simp only [shiftMate, action, partners, get_fn, relabel, round]

private def indexPerm (x : State) : Equiv.Perm Label :=
  cornerIndexEquiv.trans ((Equiv.mk (pos x) (pos x⁻¹) (pos_inv x) (inv_pos x)).trans
    cornerIndexEquiv.symm)

private def oddColor (i : Label) : Bool :=
  decide (cornerParity (cornerFromIndex i) ≠ cornerParity referenceCorner)

private theorem eight (x : State) (hx : FixesReference x.val) :
    ((List.finRange 16).filter (colors (pattern x)).get).length = 8 := by
  let l := List.finRange 16
  have perm : (l.map (indexPerm x)).Perm l := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange 16).map (indexPerm x).injective)
      (List.nodup_finRange 16)).mpr
    intro i
    obtain ⟨j, rfl⟩ := (indexPerm x).surjective i
    exact iff_of_true (List.mem_map_of_mem (List.mem_finRange _)) (List.mem_finRange _)
  have eq : oddColor ∘ indexPerm x = (colors (pattern x)).get := by
    have hr : pos x referenceCorner = referenceCorner := congrArg Prod.fst (hx 0)
    funext i
    simp only [Function.comp_apply, colors, get_fn, pattern, hr, oddColor]
    change decide (cornerParity (cornerFromIndex (cornerToIndex (pos x (cornerFromIndex i)))) ≠ _) = _
    rw [round]
  have h := (perm.filter oddColor).length_eq
  rw [List.filter_map, List.length_map, eq] at h
  exact h.trans (by decide +kernel)

theorem colors_mem (x : State) (hx : FixesReference x.val) :
    colors (pattern x) ∈ subsets := by
  let c := colors (pattern x)
  let l := (List.finRange 16).filter c.get
  refine List.mem_filterMap.mpr ⟨l, List.mem_sublistsLen.mpr ⟨List.filter_sublist,
    eight x hx⟩, ?_⟩
  have eq (i : Label) : l.contains i = c.get i := by
    simp [l]
  have h : c.get 15 = false := by
    simp [c, colors, get_fn, pattern, reference_index_fifteen]
  rw [eq, h]
  exact congrArg some (vec_eq fun i => (get_fn _ i).trans (eq i))

/-! ### Every canonical pattern is enumerated -/

/-- A fixed-point-free, color-preserving involution of the labels in `L`
that fixes every other label. -/
def IsPairing (c : Colors) (L : List Label) (m : Partners) : Prop :=
  (∀ i, i ∉ L → m.get i = i) ∧
  ∀ i ∈ L, m.get i ∈ L ∧ m.get i ≠ i ∧ m.get (m.get i) = i ∧ c.get (m.get i) = c.get i

private theorem fixed_all {m : Partners} (h : ∀ i, m.get i = i) :
    m ∈ [Vector.ofFn (id : Label → Label)] :=
  List.mem_singleton.mpr (vec_eq fun i => (h i).trans (get_fn id i).symm)

theorem pairings_complete (c : Colors) : ∀ (n : Nat) (L : List Label) (m : Partners),
    L.Nodup → L.length ≤ n → IsPairing c L m → m ∈ pairings c n L := by
  intro n
  induction n with
  | zero =>
    intro L m _ hl hm
    obtain rfl : L = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)
    exact fixed_all fun i => hm.1 i List.not_mem_nil
  | succ n ih =>
    intro L m nd hl hm
    cases L with
    | nil => exact fixed_all fun i => hm.1 i List.not_mem_nil
    | cons a rest =>
      obtain ⟨ha, nd'⟩ := List.nodup_cons.mp nd
      obtain ⟨b, hb⟩ : ∃ b, m.get a = b := ⟨_, rfl⟩
      obtain ⟨bmem, bne, bb, bc⟩ := hm.2 a List.mem_cons_self
      rw [hb] at bmem bne bb bc
      have brest : b ∈ rest := (List.mem_cons.mp bmem).resolve_left bne
      have hab : a ≠ b := fun e => ha (e ▸ brest)
      let m' : Partners := Vector.ofFn fun i => if i = a ∨ i = b then i else m.get i
      let rest' := rest.filter (· != b)
      have mem' (i : Label) : i ∈ rest' ↔ i ∈ rest ∧ i ≠ b := by simp [rest']
      have keep {i : Label} (ia : i ≠ a) (ib : i ≠ b) : m'.get i = m.get i := by
        simp only [m', get_fn]
        rw [ite_eq_right (by rintro (h | h) <;> contradiction)]
      have sub : IsPairing c rest' m' := by
        constructor
        · intro i hi
          by_cases ia : i = a
          · simp only [m', get_fn]; rw [ite_eq_left (Or.inl ia)]
          by_cases ib : i = b
          · simp only [m', get_fn]; rw [ite_eq_left (Or.inr ib)]
          rw [keep ia ib]
          apply hm.1 i
          intro hi'
          rcases List.mem_cons.mp hi' with e | hi'
          · exact ia e
          · exact hi ((mem' i).mpr ⟨hi', ib⟩)
        · intro i hi
          obtain ⟨ir, ib⟩ := (mem' i).mp hi
          have ia : i ≠ a := fun e => ha (e ▸ ir)
          obtain ⟨mi, mne, mm, mc⟩ := hm.2 i (List.mem_cons_of_mem a ir)
          have mia : m.get i ≠ a := fun e => ib (calc
            i = m.get (m.get i) := mm.symm
            _ = m.get a := by rw [e]
            _ = b := hb)
          have mib : m.get i ≠ b := fun e => ia (calc
            i = m.get (m.get i) := mm.symm
            _ = m.get b := by rw [e]
            _ = a := bb)
          rw [keep ia ib, keep mia mib]
          exact ⟨(mem' _).mpr ⟨(List.mem_cons.mp mi).resolve_left mia, mib⟩, mne, mm, mc⟩
      have conv : (Vector.ofFn fun i => if i = a then b else if i = b then a else m'.get i) = m := by
        apply vec_eq
        intro i
        rw [get_fn]
        by_cases ia : i = a
        · rw [ite_eq_left ia, ia, hb]
        by_cases ib : i = b
        · rw [ite_eq_right ia, ite_eq_left ib, ib, bb]
        rw [ite_eq_right ia, ite_eq_right ib, keep ia ib]
      simp only [pairings]
      refine List.mem_flatMap.mpr ⟨b, brest, ?_⟩
      rw [ite_eq_left bc.symm]
      refine List.mem_map.mpr ⟨m', ih rest' m' (nd'.filter _) ?_ sub, conv⟩
      exact (List.length_filter_le _ _).trans (Nat.le_of_succ_le_succ hl)

private theorem parity_opposite : ∀ c : Corner, cornerParity (opposite c) = cornerParity c := by
  decide +kernel

theorem color_mate (x : State) (c : Corner) :
    (pattern x).color ((pattern x).mate c) = (pattern x).color c := by
  simp only [pattern, inv_pos, parity_opposite]

private theorem index_round (i : Label) : cornerToIndex (cornerFromIndex i) = i :=
  cornerIndexEquiv.symm_apply_apply i

theorem partners_pairing (x : State) :
    IsPairing (colors (pattern x)) (List.finRange 16) (partners (pattern x)) := by
  refine ⟨fun i hi => absurd (List.mem_finRange i) hi, fun i _ => ?_⟩
  simp only [partners, colors, get_fn, round]
  refine ⟨List.mem_finRange _, fun e => mate_ne x (cornerFromIndex i) ?_,
    by rw [mate_involution, index_round], color_mate x _⟩
  rw [← round ((pattern x).mate _), e]

private theorem mask_le {p q : Pattern} (h : code p ≤ code q) : mask p ≤ mask q := by
  have lt := matching_lt q
  unfold code at h
  generalize 256^16 = K at *
  by_contra hlt
  have h2 : K * (mask q + 1) ≤ K * mask p := Nat.mul_le_mul_left K (by omega)
  rw [Nat.mul_succ] at h2
  omega

private theorem matching_le {p q : Pattern} (h : code p ≤ code q) (e : mask p = mask q) :
    matching p ≤ matching q := by
  unfold code at h
  rw [e] at h
  omega

/-- The compiled enumeration contains the code of every canonical pattern
of a state that fixes the reference piece. -/
theorem catalog_complete (x : State) (hx : FixesReference x.val)
    (hc : pattern x ∈ canonical) : code (pattern x) ∈ catalog := by
  unfold catalog enumerate
  refine List.mem_flatMap.mpr ⟨colors (pattern x), List.mem_filter.mpr
    ⟨colors_mem x hx, ?_⟩, ?_⟩
  · simp only [minimal]
    refine List.all_eq_true.mpr fun a ha => ?_
    obtain ⟨f, -, rfl⟩ := List.mem_map.mp ha
    rw [shift_color, bits_colors, bits_colors]
    exact decide_eq_true (mask_le (hc f))
  · simp only [cellsAt]
    refine List.mem_filterMap.mpr ⟨partners (pattern x), pairings_complete _ 16 _ _
      (List.nodup_finRange 16) (by simp) (partners_pairing x), ?_⟩
    rw [ite_eq_left, bytes_partners, bits_colors]
    · rfl
    refine List.all_eq_true.mpr fun a ha => ?_
    obtain ⟨hmem, htie⟩ := List.mem_filter.mp ha
    obtain ⟨f, -, rfl⟩ := List.mem_map.mp hmem
    rw [shift_color, bits_colors, bits_colors] at htie
    rw [shift_mate, bytes_partners, bytes_partners]
    exact decide_eq_true (matching_le (hc f) (beq_iff_eq.mp htie).symm)

/-! ### Sticker rows and frame images -/

private theorem get_n {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by simp [Vector.get]; rfl

private theorem vext {α : Type} {n : Nat} {v w : Vector α n}
    (h : ∀ i : Fin n, v.get i = w.get i) : v = w := by
  apply Vector.ext
  intro i hi
  exact h ⟨i, hi⟩

private theorem site_round (s : StickerSite) : siteFromIndex (siteToIndex s) = s :=
  siteIndexEquiv.apply_symm_apply s

/-- A row lists the image of every sticker site of a state. -/
def Represents (r : Row) (x : State) : Prop :=
  ∀ i, x.val (siteFromIndex i) = siteFromIndex (r.get i)

theorem row_rep (w : List Letter) : Represents (row w) (endpoint w) := by
  intro i
  simp only [row, get_n]
  exact wordPerm_site w i

def frameRow (f : Frame) : FrameRow where
  fwd := Vector.ofFn fun i => siteToIndex (f.sitePerm (siteFromIndex i))
  bwd := Vector.ofFn fun i => siteToIndex (f.sitePerm⁻¹ (siteFromIndex i))

def frameList : List FrameRow := frames.map frameRow

def frameData : Frames := Frames.ofRows frameList.toArray

theorem frameData_rows : frameData.rows = frameList.toArray := rfl

theorem frameRow_mem {fs : Frames} (hfs : fs.rows = frameList.toArray) (f : Frame) :
    frameRow f ∈ fs.rows := by
  rw [hfs]
  exact List.mem_toArray.mpr (List.mem_map.mpr ⟨f, frame_mem f, rfl⟩)

theorem conj_rep {r : Row} {x : State} (h : Represents r x) (f : Frame) :
    Represents (conj (frameRow f) r) (reframeState f x) := by
  intro i
  have e := h (siteToIndex (f.sitePerm⁻¹ (siteFromIndex i)))
  rw [site_round] at e
  simp only [conj, frameRow, get_n, site_round]
  show (reframing f x.val) (siteFromIndex i) = _
  rw [reframing_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, e]

private theorem ref_site : ∀ a : Fin 4, siteFromIndex (refSite a) = (referenceCorner, a) := by
  decide

theorem matches_iff {r : Row} {g : State} (h : Represents r g) (q : Frame) :
    matchesPose r (frameRow q) = true ↔
      ∀ a : Axis, q.sitePerm (referenceCorner, a) = g.val (referenceCorner, a) := by
  simp only [matchesPose, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
  constructor
  · intro hm a
    have e := congrArg siteFromIndex (hm a)
    simp only [frameRow, get_n, site_round, ref_site] at e
    rw [e, ← h, ref_site]
  · intro hq a
    apply siteIndexEquiv.injective
    change siteFromIndex _ = siteFromIndex _
    simp only [frameRow, get_n, site_round, ref_site]
    rw [hq, ← ref_site a, h]

theorem pose_eq {fs : Frames} (hfs : fs.rows = frameList.toArray) {r : Row} {g : State}
    (h : Represents r g) : pose fs r = some (frameRow (referencePose g)) := by
  have unique (q : FrameRow) (hq : q ∈ fs.rows) (hm : matchesPose r q = true) :
      q = frameRow (referencePose g) := by
    rw [hfs] at hq
    have hl := List.mem_toArray.mp hq
    unfold frameList at hl
    obtain ⟨Q, _, rfl⟩ := List.mem_map.mp hl
    have e : Q = referencePose g := Frame.determined_at _ _ referenceCorner fun a => by
      rw [(matches_iff h Q).mp hm a, (referencePose_spec g).2 a]
    rw [e]
  have own : matchesPose r (frameRow (referencePose g)) = true :=
    (matches_iff h _).mpr fun a => ((referencePose_spec g).2 a).symm
  have scan : fs.rows.find? (matchesPose r) = some (frameRow (referencePose g)) := by
    cases e : fs.rows.find? (matchesPose r) with
    | some q => rw [unique q (Array.mem_of_find?_eq_some e) (Array.find?_some e)]
    | none => exact absurd own (Array.find?_eq_none.mp e _ (frameRow_mem hfs _))
  unfold pose
  split
  · rename_i q e
    split
    · rename_i hm
      rw [unique q (Array.mem_of_getElem? e) hm]
    · exact scan
  · exact scan

theorem imageRow_rep' {fs : Frames} (hfs : fs.rows = frameList.toArray) {r : Row} {x : State}
    (h : Represents r x) (f : Frame) : Represents (imageRow fs (frameRow f) r) (image f x) := by
  intro i
  simp only [imageRow, pose_eq hfs (conj_rep h f)]
  show ((referencePose (reframeState f x)).sitePerm⁻¹ * (reframeState f x).val)
    (siteFromIndex i) = _
  rw [Equiv.Perm.mul_apply, conj_rep h f i]
  simp only [frameRow, get_n, site_round]

theorem imageRow_rep {r : Row} {x : State} (h : Represents r x) (f : Frame) :
    Represents (imageRow frameData (frameRow f) r) (image f x) :=
  imageRow_rep' frameData_rows h f

/-! The computed code of a row is the code of the represented pattern. -/

theorem pos_rep {r : Row} {x : State} (h : Represents r x) (i : Label) :
    pos x (cornerFromIndex i) = cornerFromIndex (posIdx r i) := by
  have e : ∀ i : Label, siteFromIndex ⟨4 * i.val, by omega⟩ = (cornerFromIndex i, 0) := by
    decide
  unfold pos
  rw [← e, h]
  rfl

private theorem parity_idx : ∀ i : Label,
    cornerParity (cornerFromIndex i) = if oddIdx i then 1 else -1 := by
  decide +kernel

theorem colors_rep {r : Row} {x : State} (h : Represents r x) :
    colorsRow r = colors (pattern x) := by
  apply vec_eq
  intro i
  simp only [colorsRow, colors, get_fn, pattern]
  rw [← reference_index_fifteen, pos_rep h, pos_rep h, parity_idx, parity_idx]
  cases oddIdx (posIdx r i) <;> cases oddIdx (posIdx r 15) <;> decide

private theorem opposite_idx : ∀ i : Label,
    opposite (cornerFromIndex i) = cornerFromIndex ⟨15 - i.val, by omega⟩ := by
  decide

theorem posIdx_inj {r : Row} {x : State} (h : Represents r x) {i j : Label}
    (e : posIdx r i = posIdx r j) : i = j := by
  have c := congrArg cornerFromIndex e
  rw [← pos_rep h, ← pos_rep h] at c
  exact cornerIndexEquiv.injective (pos_inj x c)

theorem partners_rep {r : Row} {x : State} (h : Represents r x) :
    partnersRow r = partners (pattern x) := by
  apply vec_eq
  intro i
  simp only [partnersRow, invRow, partners, get_fn]
  have hm : posIdx r (cornerToIndex ((pattern x).mate (cornerFromIndex i))) =
      ⟨15 - (posIdx r i).val, by omega⟩ := by
    apply cornerIndexEquiv.injective
    change cornerFromIndex _ = cornerFromIndex _
    rw [← pos_rep h, round, mate_spec, pos_rep h, opposite_idx]
  cases e : (List.finRange 16).find? (fun j => posIdx r j == ⟨15 - (posIdx r i).val, by omega⟩) with
  | some j =>
    have hj := List.find?_some e
    simp only [beq_iff_eq] at hj
    exact posIdx_inj h (hj.trans hm.symm)
  | none =>
    exact absurd (beq_iff_eq.mpr hm) (List.find?_eq_none.mp e _ (List.mem_finRange _))

theorem rowCode_rep {r : Row} {x : State} (h : Represents r x) :
    rowCode r = code (pattern x) := by
  rw [rowCode, partners_rep h, colors_rep h, bytes_partners, bits_colors]
  rfl

/-! ### Images of the target -/

/-- All normalized frame images of a word. -/
def targetRowsOf (w : List Letter) : List Row :=
  frames.map fun k => imageRow frameData (frameRow k) (row w)

def targetRows : List Row := targetRowsOf target

theorem target_mem (k : Frame) : imageRow frameData (frameRow k) (row target) ∈ targetRows :=
  List.mem_map.mpr ⟨k, frame_mem k, rfl⟩

/-! ### Short words -/

def wordsUpTo : Nat → List (List Letter)
  | 0 => [[]]
  | n+1 => [] :: (List.finRange 92).flatMap fun j => (wordsUpTo n).map (j :: ·)

theorem mem_wordsUpTo : ∀ {n : Nat} {w : List Letter}, w.length ≤ n → w ∈ wordsUpTo n
  | 0, w, h => by
    obtain rfl : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)
    simp [wordsUpTo]
  | n+1, [], _ => by simp [wordsUpTo]
  | n+1, j :: w, h => List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange _,
      List.mem_map.mpr ⟨w, mem_wordsUpTo (by simpa using h), rfl⟩⟩)

end GodsNumber.STM17.Antipodal
