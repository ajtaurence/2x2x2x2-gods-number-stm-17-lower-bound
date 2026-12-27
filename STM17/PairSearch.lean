import STM17.CellCatalog
import STM17.PairKernel

/-!
Soundness of the full-depth cell search in `PairKernel`.
-/
namespace GodsNumber.STM17.Antipodal

open Geometry CubieEncoding

/-! ### Loops, reads and writes -/

theorem iter_ind {α : Type} {f : Nat → α → α} (P : Nat → α → Prop) :
    ∀ (n i : Nat) (a : α), P i a → (∀ j a, i ≤ j → j < i + n → P j a → P (j+1) (f j a)) →
      P (i+n) (iter f n i a)
  | 0, _, _, h, _ => h
  | n+1, i, a, h, step => by
    have := iter_ind P n (i+1) (f i a) (step i a (Nat.le_refl _) (by omega) h)
      fun j a h1 h2 => step j a (by omega) (by omega)
    rw [iter, show i + (n+1) = i + 1 + n by omega]
    exact this

/-- The form for a goal about the result of a loop. -/
theorem iter_zero {α : Type} {f : Nat → α → α} {n : Nat} {a : α} (P : Nat → α → Prop)
    (Q : α → Prop) (start : P 0 a) (step : ∀ j a, j < n → P j a → P (j+1) (f j a))
    (done : ∀ a, P n a → Q a) : Q (iter f n 0 a) :=
  done _ (by
    have h := iter_ind P n 0 a start fun j a _ h => step j a (by omega)
    rwa [Nat.zero_add] at h)

theorem every_spec {f : Nat → Bool} : ∀ {n i : Nat}, every f n i = true →
    ∀ j, i ≤ j → j < i + n → f j = true
  | 0, _, _, j, h1, h2 => by omega
  | n+1, i, h, j, h1, h2 => by
    simp only [every, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact h.1
    · exact every_spec h.2 j h1 (by omega)

theorem everyTask_spec {f : Nat → Bool} {block n : Nat} (h : everyTask f block n = true) :
    ∀ j < n, f j = true := by
  intro j hj
  have h := List.all_eq_true.mp h _ (List.mem_map.mpr ⟨j / (block+1), List.mem_range.mpr
    (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt hj))), rfl⟩)
  have h : every f (min (block+1) (n - j / (block+1) * (block+1))) (j / (block+1) * (block+1)) = true := h
  have e := Nat.div_add_mod j (block+1)
  have l : j % (block+1) < block+1 := Nat.mod_lt j (Nat.succ_pos block)
  rw [Nat.mul_comm] at e
  generalize j / (block+1) * (block+1) = s at h e
  exact every_spec h j (by omega) (by omega)

theorem nat64 {r : Nat} (h : r < 4294967295) : r.toUInt64.toNat = r := by
  rw [Nat.toUInt64, UInt64.toNat_ofNat']
  omega

theorem toUInt64_toNat (x : UInt64) : x.toNat.toUInt64 = x := UInt64.ofNat_toNat

theorem usz {r : Nat} (h : r < 4294967296) : r.toUSize.toNat = r := by
  rw [Nat.toUSize, USize.toNat_ofNat']
  rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> omega

theorem word_get {a : Array Nat} {i : Nat} (h : i < a.size) (hs : a.size < 4294967295) :
    word a i.toUSize = a[i].toUInt64 := by
  have lt : i.toUSize < a.size.toUSize := by
    rw [USize.lt_iff_toNat_lt, usz (by omega), usz (by omega)]
    exact h
  unfold word
  rw [dite_eq_left lt]
  simp only [Array.uget, usz (show i < 4294967296 by omega)]

/-! ### The join -/

/-- The probe sequence of length n from i meets the value v before a vacancy. -/
def Reach (slots : Array Nat) (mask : USize) (v : UInt64) : Nat → USize → Prop
  | 0, _ => False
  | n+1, i => ∃ h : i &&& mask < slots.size.toUSize,
      (slots.uget (i &&& mask) (usize_lt h)).toUInt64 ≠ 0 ∧
      ((slots.uget (i &&& mask) (usize_lt h)).toUInt64 = v ∨ Reach slots mask v n (i+1))

/-- Filling a vacancy does not break other probe sequences. -/
theorem Reach.set {slots : Array Nat} {mask : USize} {w x : UInt64} {k : USize}
    (hk : k < slots.size.toUSize) (vac : (slots.uget k (usize_lt hk)).toUInt64 = 0) :
    ∀ {n : Nat} {i : USize}, Reach slots mask w n i →
      Reach (slots.uset k x.toNat (usize_lt hk)) mask w n i
  | 0, _, h => h
  | n+1, i, ⟨h, ne, r⟩ => by
    have diff : k.toNat ≠ (i &&& mask).toNat := by
      intro e
      apply ne
      have e' : k = i &&& mask := USize.toNat_inj.mp e
      subst e'
      exact vac
    have same : (slots.uset k x.toNat (usize_lt hk)).uget (i &&& mask)
        (by simpa [Array.uset] using usize_lt h) = slots.uget (i &&& mask) (usize_lt h) := by
      simp only [Array.uget, Array.uset]
      exact Array.getElem_set_ne _ _ diff
    refine ⟨by simpa [Array.uset] using h, ?_, ?_⟩
    · rw [same]; exact ne
    · rw [same]
      exact r.imp_right (Reach.set hk vac)

private theorem pack_nat (h r : UInt64) (hr : r.toNat < 4294967295) :
    (pack h r).toNat = h.toNat / 2^33 * 2^32 + (r.toNat + 1) := by
  have lt := h.toNat_lt
  have e : (r+1).toNat = r.toNat + 1 := by
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt (by have : (1 : UInt64).toNat = 1 := rfl; omega)
  simp only [pack, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, e]
  have h1 : (33 : UInt64).toNat % 64 = 33 := rfl
  have h2 : (32 : UInt64).toNat % 64 = 32 := rfl
  rw [h1, h2, Nat.shiftRight_eq_div_pow]
  have small : h.toNat / 2^33 < 2^31 := by omega
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), ← Nat.shiftLeft_eq,
    ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]

theorem pack_ne (h r : UInt64) (hr : r.toNat < 4294967295) : pack h r ≠ 0 := by
  intro e
  have := congrArg UInt64.toNat e
  rw [pack_nat h r hr] at this
  simp at this

theorem pack_tag (h r : UInt64) (hr : r.toNat < 4294967295) : sameTag h (pack h r) = true := by
  simp only [sameTag, beq_iff_eq]
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_shiftRight, pack_nat h r hr]
  have h1 : (33 : UInt64).toNat % 64 = 33 := rfl
  have h2 : (32 : UInt64).toNat % 64 = 32 := rfl
  rw [h1, h2, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  omega

theorem pack_record (h : UInt64) (r : Nat) (hr : r < 4294967295) :
    recordOf (pack h r.toUInt64) = r.toUSize := by
  have hn : r.toUInt64.toNat = r := nat64 hr
  have p := pack_nat h r.toUInt64 (by omega)
  rw [hn] at p
  apply USize.toNat_inj.mp
  unfold recordOf
  have a : (pack h r.toUInt64 &&& 0xffffffff).toNat = r + 1 := by
    rw [UInt64.toNat_and, p]
    have : (0xffffffff : UInt64).toNat = 2^32 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have b : (pack h r.toUInt64 &&& 0xffffffff) - 1 = r.toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, a]; exact Nat.le_add_left _ _), a, hn]
    rfl
  rw [b]
  simp only [UInt64.toNat_toUSize, hn, Nat.toUSize, USize.toNat_ofNat']

/-- Group g has high word hi and holds the low word lo. -/
def Member (G : Groups) (g : USize) (hi lo : UInt64) : Prop :=
  g.toNat < G.heads.size ∧ word G.heads g = hi ∧ ∃ m, G.members[g.toNat]? = some m ∧ lo.toNat ∈ m

/-- Heads and members agree in number, and group numbers fit in a tag. -/
def Sane (G : Groups) : Prop := G.heads.size = G.members.size ∧ G.heads.size < 4294967295

/-- What a later step keeps of an earlier state. -/
def Keeps (mask : USize) (G G' : Groups) : Prop :=
  (∀ v n i, Reach G.slots mask v n i → Reach G'.slots mask v n i) ∧
    ∀ g hi lo, Member G g hi lo → Member G' g hi lo

theorem Keeps.refl (mask : USize) (G : Groups) : Keeps mask G G :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩

theorem word_push {a : Array Nat} {g : USize} (hg : g.toNat < a.size) (hs : a.size + 1 < 4294967295)
    (x : Nat) : word (a.push x) g = word a g := by
  have e : g = g.toNat.toUSize := USize.ofNat_toNat.symm
  rw [e, word_get (by simp; omega) (by simp; omega), word_get hg (by omega)]
  simp [Array.getElem_push_lt hg]

theorem store_failed (mask : USize) (hi lo h : UInt64) :
    ∀ (n : Nat) (i : USize) (G : Groups), G.slots = #[] → (store mask hi lo h n i G).slots = #[]
  | 0, _, ⟨_, _, _⟩, _ => rfl
  | n+1, i, ⟨slots, heads, members⟩, e => by
    dsimp only at e
    subst e
    unfold store
    split
    · rename_i hs
      exact absurd (usize_lt hs) (Nat.not_lt_zero _)
    · rfl

theorem addTo_spec (G : Groups) (k : USize) (lo : UInt64) (sane : Sane G) :
    (addTo G k lo).slots = #[] ∨ ((addTo G k lo).slots = G.slots ∧
      (addTo G k lo).heads = G.heads ∧ Sane (addTo G k lo) ∧ k.toNat < G.heads.size ∧
      (∃ m, (addTo G k lo).members[k.toNat]? = some m ∧ lo.toNat ∈ m) ∧
      ∀ g hi lo', Member G g hi lo' → Member (addTo G k lo) g hi lo') := by
  obtain ⟨slots, heads, members⟩ := G
  obtain ⟨sz, small⟩ := sane
  dsimp only at sz small
  dsimp only [addTo]
  split
  · rename_i hk0
    have hk := usize_lt hk0
    right
    have e : ∀ h' : k.toNat < (members.uset k #[] hk).size, (members.uset k #[] hk).uset k
        ((members.uget k hk).push lo.toNat) h' =
        members.set k.toNat ((members[k.toNat]).push lo.toNat) hk := by
      intro h'
      simp [Array.uset, Array.uget]
    refine ⟨rfl, rfl, ⟨?_, small⟩, by rw [sz]; exact hk,
      ⟨(members[k.toNat]).push lo.toNat, ?_, by simp⟩, ?_⟩
    · simp only [e, Array.size_set, sz]
    · simp only [e, Array.getElem?_set_self hk]
    rintro g hi lo' ⟨h1, h2, m, hm, mem⟩
    refine ⟨h1, h2, ?_⟩
    simp only [e]
    by_cases same : k.toNat = g.toNat
    · dsimp only at hm
      rw [← same] at hm ⊢
      rw [Array.getElem?_eq_getElem hk] at hm
      obtain rfl := Option.some.inj hm
      exact ⟨_, Array.getElem?_set_self hk, Array.mem_push.mpr (.inl mem)⟩
    · exact ⟨m, by rw [Array.getElem?_set_ne hk same]; exact hm, mem⟩
  · exact .inl rfl

theorem store_spec {mask : USize} {hi lo h : UInt64} :
    ∀ (n : Nat) (i : USize) (G : Groups), Sane G →
      (store mask hi lo h n i G).slots = #[] ∨ (Sane (store mask hi lo h n i G) ∧
        (∃ v, sameTag h v = true ∧ Reach (store mask hi lo h n i G).slots mask v n i ∧
          Member (store mask hi lo h n i G) (recordOf v) hi lo) ∧
        Keeps mask G (store mask hi lo h n i G))
  | 0, _, ⟨_, _, _⟩, _ => .inl rfl
  | n+1, i, ⟨slots, heads, members⟩, sane => by
    have sane0 := sane
    obtain ⟨sz, small⟩ := sane
    dsimp only at sz small
    unfold store
    split
    · rename_i hs
      dsimp only
      split
      · rename_i vac
        split
        · rename_i room
          right
          have hr : heads.size < 4294967295 := by omega
          have hr' : heads.size.toUInt64.toNat < 4294967295 := by rw [nat64 hr]; exact hr
          have k : heads.size.toUSize.toNat = heads.size := usz (by omega)
          refine ⟨⟨by simp [sz], by simp; omega⟩, ⟨_, pack_tag h _ hr',
            ⟨by simpa [Array.uset] using hs, ?_, .inl ?_⟩, ?_⟩, ?_⟩
          · simp only [Array.uget, Array.uset, Array.getElem_set_self, toUInt64_toNat]
            exact pack_ne h _ hr'
          · simp only [Array.uget, Array.uset, Array.getElem_set_self, toUInt64_toNat]
          · rw [pack_record h _ hr]
            refine ⟨?_, ?_, ⟨#[lo.toNat], ?_, by simp⟩⟩
            · rw [k]; simp
            · rw [word_get (by simp) (by simp; omega)]
              simp
            · rw [k, sz]; simp
          · refine ⟨fun v n' i' r => Reach.set hs vac r, ?_⟩
            rintro g hi' lo' ⟨h1, h2, m, hm, mem⟩
            dsimp only at h1 h2 hm
            have h1' : g.toNat < members.size := sz ▸ h1
            refine ⟨by simp; omega, by dsimp only; rw [word_push h1 room]; exact h2, m, ?_, mem⟩
            rw [Array.getElem?_eq_getElem h1'] at hm
            simp [Array.getElem?_push, h1', Nat.ne_of_lt h1', hm]
        · exact .inl rfl
      · rename_i occ
        split
        · rename_i found
          simp only [Bool.and_eq_true, beq_iff_eq] at found
          rcases addTo_spec ⟨slots, heads, members⟩ (recordOf (slots.uget (i &&& mask) (usize_lt hs)).toUInt64)
              lo sane0 with e | ⟨es, eh, sane', hk, ⟨m, hm, mem⟩, keep⟩
          · exact .inl e
          right
          refine ⟨sane', ⟨_, found.1, ?_, ?_⟩, ?_⟩
          · rw [es]
            exact ⟨hs, occ, .inl rfl⟩
          · exact ⟨by rw [eh]; exact hk, by rw [eh]; exact found.2, m, hm, mem⟩
          · exact ⟨fun v n i r => by rw [es]; exact r, keep⟩
        · rcases store_spec n (i+1) ⟨slots, heads, members⟩ sane0 with e | ⟨sane', ⟨v, tv, rv, mv⟩, keep⟩
          · exact .inl e
          · right
            refine ⟨sane', ⟨v, tv, ?_, mv⟩, keep⟩
            have self : Reach slots mask (slots.uget (i &&& mask) (usize_lt hs)).toUInt64 (n+1) i :=
              ⟨hs, occ, .inl rfl⟩
            obtain ⟨h1, h2, _⟩ := keep.1 _ _ _ self
            exact ⟨h1, h2, .inr rv⟩
    · exact .inl rfl

theorem Keeps.trans {mask : USize} {a b c : Groups} (h : Keeps mask a b) (h' : Keeps mask b c) :
    Keeps mask a c :=
  ⟨fun v n i r => h'.1 v n i (h.1 v n i r), fun g hi lo m => h'.2 g hi lo (h.2 g hi lo m)⟩

/-- Every stored record of color zero is found from the start of its probe sequence. -/
def Stored (G : Groups) (mask : USize) (hi lo : UInt64) : Prop :=
  ∃ v, sameTag (keyHash hi) v = true ∧ Reach G.slots mask v fuel (slotOf (keyHash hi)) ∧
    Member G (recordOf v) hi lo

theorem storeSlots_spec {b E : Array Nat} {mask : USize} {size : Nat} (G : Groups) (sane : Sane G) :
    (storeSlots b E mask size G).slots = #[] ∨ ∀ k < size, word E k.toUSize ≠ 0 →
      Stored (storeSlots b E mask size G) mask (recHi b (recordOf (word E k.toUSize)))
        (recLo b (recordOf (word E k.toUSize))) := by
  have main := iter_ind (f := fun k G =>
    let v := word E k.toUSize
    if v = 0 then G
    else
      let r := recordOf v
      let hi := recHi b r
      let h := keyHash hi
      store mask hi (recLo b r) h fuel (slotOf h) G)
    (fun m G => G.slots = #[] ∨ (Sane G ∧ ∀ k < m, word E k.toUSize ≠ 0 →
      Stored G mask (recHi b (recordOf (word E k.toUSize))) (recLo b (recordOf (word E k.toUSize)))))
    size 0 G (.inr ⟨sane, fun k hk => by omega⟩) ?_
  · rw [Nat.zero_add] at main
    exact main.imp_right (·.2)
  intro m s _ _ inv
  dsimp only
  split
  · rename_i z
    refine inv.imp_right fun ⟨sane, inv⟩ => ⟨sane, fun k hk hc => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact inv k hk hc
    · exact absurd z hc
  · rename_i nz
    rcases inv with e | ⟨sane, inv⟩
    · exact .inl (store_failed _ _ _ _ _ _ _ e)
    rcases store_spec (mask := mask) (hi := recHi b (recordOf (word E m.toUSize)))
        (lo := recLo b (recordOf (word E m.toUSize)))
        (h := keyHash (recHi b (recordOf (word E m.toUSize)))) fuel
        (slotOf (keyHash (recHi b (recordOf (word E m.toUSize))))) s sane with
      e | ⟨sane', new, keep⟩
    · exact .inl e
    refine .inr ⟨sane', fun k hk hc => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · obtain ⟨v, tv, rv, mv⟩ := inv k hk hc
      exact ⟨v, tv, keep.1 _ _ _ rv, keep.2 _ _ _ mv⟩
    · exact new

/-! ### The quick join -/

/-- The slot value v records the key k with hash h. -/
def Names (b : Array Nat) (k : Key) (h v : UInt64) : Prop :=
  sameTag h v = true ∧ recHi b (recordOf v) = k.hi ∧ recLo b (recordOf v) = k.lo

theorem insert_spec {b : Array Nat} {mask : USize} {k : Key} {h r : UInt64}
    (hr : r.toNat < 4294967295) (named : Names b k h (pack h r)) :
    ∀ (n : Nat) (i : USize) (slots : Array Nat),
      insert b mask k h r n i slots = #[] ∨
      ((∃ v, Names b k h v ∧ Reach (insert b mask k h r n i slots) mask v n i) ∧
        ∀ v n' i', Reach slots mask v n' i' →
          Reach (insert b mask k h r n i slots) mask v n' i')
  | 0, _, _ => .inl rfl
  | n+1, i, slots => by
    unfold insert
    split
    · rename_i hi
      dsimp only
      split
      · rename_i vac
        right
        refine ⟨⟨_, named, by simpa [Array.uset] using hi, ?_⟩, fun v n' i' =>
          Reach.set hi vac⟩
        simp only [Array.uget, Array.uset, Array.getElem_set_self, toUInt64_toNat]
        exact ⟨pack_ne h r hr, .inl trivial⟩
      · rename_i occ
        split
        · rename_i same
          simp only [Bool.and_eq_true, beq_iff_eq] at same
          exact .inr ⟨⟨_, ⟨same.1.1, same.1.2, same.2⟩, hi, occ, .inl rfl⟩, fun _ _ _ h => h⟩
        · refine (insert_spec hr named n (i+1) slots).imp_right ?_
          rintro ⟨⟨v, nv, rv⟩, keep⟩
          refine ⟨⟨v, nv, ?_⟩, keep⟩
          have self : Reach slots mask (slots.uget (i &&& mask) (usize_lt hi)).toUInt64 (n+1) i :=
            ⟨hi, occ, .inl rfl⟩
          obtain ⟨h1, h2, _⟩ := keep _ _ _ self
          exact ⟨h1, h2, .inr rv⟩
    · exact .inl rfl

theorem absent_spec {b slots masks : Array Nat} {mask : USize} {k : Key} {h v : UInt64}
    (tag : sameTag h v = true) (hi : recHi b (recordOf v) ^^^ k.hi = color) :
    ∀ {n : Nat} {i : USize}, absent b slots masks mask k h n i = true → Reach slots mask v n i →
      related masks (recLo b (recordOf v)) k.lo = false
  | 0, _, _, r => r.elim
  | n+1, i, pass, ⟨hs, ne, r⟩ => by
    unfold absent at pass
    rw [dite_eq_left hs] at pass
    dsimp only at pass
    rw [ite_eq_right ne] at pass
    split at pass
    · exact Bool.noConfusion pass
    · rename_i no
      rcases r with e | r
      · rw [e, tag, hi] at no
        simpa using no
      · exact absent_spec tag hi pass r

private theorem insert_empty (b : Array Nat) (mask : USize) (k : Key) (h r : UInt64) (i : USize) :
    ∀ n, insert b mask k h r n i #[] = #[]
  | 0 => rfl
  | n+1 => by
    unfold insert
    split
    · rename_i h
      exact absurd (usize_lt h) (Nat.not_lt_zero _)
    · rfl

private theorem absent_empty (b masks : Array Nat) (mask : USize) (k : Key) (h : UInt64) (i : USize) :
    ∀ n, absent b #[] masks mask k h n i = false
  | 0 => rfl
  | n+1 => by
    unfold absent
    split
    · rename_i h
      exact absurd (usize_lt h) (Nat.not_lt_zero _)
    · rfl

theorem insertAll_spec {b : Array Nat} {mask : USize} {limit n : Nat} (hn : n < 4294967295)
    (slots : Array Nat) : insertAll b mask limit n slots = #[] ∨ ∀ r < n, recHi b r.toUSize &&& color = 0 →
      ∃ v, Names b ⟨recHi b r.toUSize, recLo b r.toUSize⟩ (keyHash (recHi b r.toUSize)) v ∧
        Reach (insertAll b mask limit n slots) mask v limit (slotOf (keyHash (recHi b r.toUSize))) := by
  have main := iter_ind (f := fun r slots =>
    let hi := recHi b r.toUSize
    if hi &&& color = 0 then
      let h := keyHash hi
      insert b mask ⟨hi, recLo b r.toUSize⟩ h r.toUInt64 limit (slotOf h) slots
    else slots) (fun m s => s = #[] ∨ ∀ r < m, recHi b r.toUSize &&& color = 0 →
      ∃ v, Names b ⟨recHi b r.toUSize, recLo b r.toUSize⟩ (keyHash (recHi b r.toUSize)) v ∧
        Reach s mask v limit (slotOf (keyHash (recHi b r.toUSize)))) n 0 slots
    (.inr fun r hr => by omega) ?_
  · rw [Nat.zero_add] at main
    exact main
  intro m s _ hm inv
  dsimp only
  split
  · rename_i zero
    have hr : m.toUInt64.toNat < 4294967295 := by
      rw [show m.toUInt64.toNat = m from nat64 (by omega)]; omega
    have named : Names b ⟨recHi b m.toUSize, recLo b m.toUSize⟩ (keyHash (recHi b m.toUSize))
        (pack (keyHash (recHi b m.toUSize)) m.toUInt64) := by
      refine ⟨pack_tag _ _ hr, ?_, ?_⟩ <;> rw [pack_record _ _ (by omega)]
    rcases insert_spec hr named limit (slotOf (keyHash (recHi b m.toUSize))) s with e | ⟨new, keep⟩
    · exact .inl e
    rcases inv with rfl | inv
    · left
      exact insert_empty ..
    · right
      intro r hr hc
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr | rfl
      · obtain ⟨v, nv, rv⟩ := inv r hr hc
        exact ⟨v, nv, keep _ _ _ rv⟩
      · exact new
  · rename_i nz
    refine inv.imp_right fun inv r hr hc => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr | rfl
    · exact inv r hr hc
    · exact absurd hc nz

theorem quickPass_spec {masks b : Array Nat} {size limit : Nat}
    (pass : quickPass masks b size limit = true)
    {r s : Nat} (hr : r < b.size/2) (hs : s < b.size/2) (zero : recHi b r.toUSize &&& color = 0)
    (one : recHi b s.toUSize &&& color ≠ 0)
    (hi : recHi b r.toUSize ^^^ recHi b s.toUSize = color) :
    related masks (recLo b r.toUSize) (recLo b s.toUSize) = false := by
  unfold quickPass at pass
  simp only [Bool.and_eq_true, decide_eq_true_eq] at pass
  obtain ⟨hn, pass⟩ := pass
  have look := every_spec pass s (Nat.zero_le _) (by omega)
  rw [ite_eq_right one] at look
  have hash : keyHash (recHi b r.toUSize) = keyHash (recHi b s.toUSize) := by
    have : recHi b r.toUSize ||| color = recHi b s.toUSize ||| color := by
      have e : recHi b r.toUSize = recHi b s.toUSize ^^^ color := by
        rw [← hi, UInt64.xor_comm (recHi b r.toUSize), ← UInt64.xor_assoc, UInt64.xor_self,
          UInt64.zero_xor]
      rw [e]
      apply UInt64.toBitVec_inj.mp
      ext i
      simp
      cases (recHi b s.toUSize).toBitVec[i] <;> cases color.toBitVec[i] <;> rfl
    rw [keyHash, this, ← keyHash]
  rcases insertAll_spec (by omega) (Array.replicate size 0) (b := b) (mask := (size-1).toUSize) (n := b.size/2) with e | st
  · rw [e] at look
    rw [absent_empty] at look
    exact Bool.noConfusion look
  · obtain ⟨v, ⟨tag, e1, e2⟩, reach⟩ := st r hr zero
    rw [hash] at tag reach
    have := absent_spec tag (by rw [e1]; exact hi) look reach
    rwa [e2] at this

/-! ### The exact table -/

/-- The slot value v names a record with high word hi and fields f. -/
def NamesE (b : Array Nat) (hi : UInt64) (f : UInt64 → UInt64) (h v : UInt64) : Prop :=
  sameTag h v = true ∧ recHi b (recordOf v) = hi ∧ fieldsEq (recLo b (recordOf v)) f = true

theorem fieldsEq_self (lo : UInt64) : fieldsEq lo (field lo) = true := by
  simp [fieldsEq]

theorem fieldsEq_congr {f g : UInt64 → UInt64} (h : ∀ j : Fin 8, f j.val.toUInt64 = g j.val.toUInt64)
    (lo : UInt64) : fieldsEq lo f = fieldsEq lo g := by
  have h0 : f 0 = g 0 := h 0
  have h1 : f 1 = g 1 := h 1
  have h2 : f 2 = g 2 := h 2
  have h3 : f 3 = g 3 := h 3
  have h4 : f 4 = g 4 := h 4
  have h5 : f 5 = g 5 := h 5
  have h6 : f 6 = g 6 := h 6
  have h7 : f 7 = g 7 := h 7
  simp only [fieldsEq, h0, h1, h2, h3, h4, h5, h6, h7]

theorem fieldHash_congr {f g : UInt64 → UInt64} (h : ∀ j : Fin 8, f j.val.toUInt64 = g j.val.toUInt64)
    (hi : UInt64) : fieldHash hi f = fieldHash hi g := by
  have h0 : f 0 = g 0 := h 0
  have h1 : f 1 = g 1 := h 1
  have h2 : f 2 = g 2 := h 2
  have h3 : f 3 = g 3 := h 3
  have h4 : f 4 = g 4 := h 4
  have h5 : f 5 = g 5 := h 5
  have h6 : f 6 = g 6 := h 6
  have h7 : f 7 = g 7 := h 7
  simp only [fieldHash, h0, h1, h2, h3, h4, h5, h6, h7]

theorem putExact_spec {b : Array Nat} {mask : USize} {hi lo h r : UInt64}
    (hr : r.toNat < 4294967295) (named : NamesE b hi (field lo) h (pack h r)) :
    ∀ (n : Nat) (i : USize) (slots : Array Nat),
      putExact b mask hi lo h r n i slots = #[] ∨
      ((∃ v, NamesE b hi (field lo) h v ∧ Reach (putExact b mask hi lo h r n i slots) mask v n i) ∧
        ∀ v n' i', Reach slots mask v n' i' → Reach (putExact b mask hi lo h r n i slots) mask v n' i')
  | 0, _, _ => .inl rfl
  | n+1, i, slots => by
    unfold putExact
    split
    · rename_i hs
      dsimp only
      split
      · rename_i vac
        right
        refine ⟨⟨_, named, by simpa [Array.uset] using hs, ?_⟩, fun v n' i' => Reach.set hs vac⟩
        simp only [Array.uget, Array.uset, Array.getElem_set_self, toUInt64_toNat]
        exact ⟨pack_ne h r hr, .inl trivial⟩
      · rename_i occ
        split
        · rename_i same
          simp only [Bool.and_eq_true, beq_iff_eq] at same
          exact .inr ⟨⟨_, ⟨same.1.1, same.1.2, same.2⟩, hs, occ, .inl rfl⟩, fun _ _ _ h => h⟩
        · refine (putExact_spec hr named n (i+1) slots).imp_right ?_
          rintro ⟨⟨v, nv, rv⟩, keep⟩
          refine ⟨⟨v, nv, ?_⟩, keep⟩
          have self : Reach slots mask (slots.uget (i &&& mask) (usize_lt hs)).toUInt64 (n+1) i :=
            ⟨hs, occ, .inl rfl⟩
          obtain ⟨h1, h2, _⟩ := keep _ _ _ self
          exact ⟨h1, h2, .inr rv⟩
    · exact .inl rfl

private theorem putExact_empty (b : Array Nat) (mask : USize) (hi lo h r : UInt64) (i : USize) :
    ∀ n, putExact b mask hi lo h r n i #[] = #[]
  | 0 => rfl
  | n+1 => by
    unfold putExact
    split
    · rename_i h
      exact absurd (usize_lt h) (Nat.not_lt_zero _)
    · rfl

theorem putAll_spec {b : Array Nat} {mask : USize} {pick : UInt64 → Bool} {n : Nat}
    (hn : n < 4294967295) (slots : Array Nat) :
    putAll b mask pick n slots = #[] ∨ ∀ r < n, pick (recHi b r.toUSize) = true →
      ∃ v, NamesE b (recHi b r.toUSize) (field (recLo b r.toUSize))
        (fieldHash (recHi b r.toUSize) (field (recLo b r.toUSize))) v ∧
        Reach (putAll b mask pick n slots) mask v fuel
          (slotOf (fieldHash (recHi b r.toUSize) (field (recLo b r.toUSize)))) := by
  have main := iter_ind (f := fun r slots =>
    let hi := recHi b r.toUSize
    if pick hi then
      let lo := recLo b r.toUSize
      let h := fieldHash hi (field lo)
      putExact b mask hi lo h r.toUInt64 fuel (slotOf h) slots
    else slots) (fun m s => s = #[] ∨ ∀ r < m, pick (recHi b r.toUSize) = true →
      ∃ v, NamesE b (recHi b r.toUSize) (field (recLo b r.toUSize))
        (fieldHash (recHi b r.toUSize) (field (recLo b r.toUSize))) v ∧
        Reach s mask v fuel (slotOf (fieldHash (recHi b r.toUSize) (field (recLo b r.toUSize)))))
    n 0 slots (.inr fun r hr => by omega) ?_
  · rw [Nat.zero_add] at main
    exact main
  intro m s _ hm inv
  dsimp only
  split
  · rename_i zero
    have hr : m.toUInt64.toNat < 4294967295 := by
      rw [show m.toUInt64.toNat = m from nat64 (by omega)]; omega
    have named : NamesE b (recHi b m.toUSize) (field (recLo b m.toUSize))
        (fieldHash (recHi b m.toUSize) (field (recLo b m.toUSize)))
        (pack (fieldHash (recHi b m.toUSize) (field (recLo b m.toUSize))) m.toUInt64) := by
      refine ⟨pack_tag _ _ hr, ?_, ?_⟩ <;> rw [pack_record _ _ (by omega)]
      exact fieldsEq_self _
    rcases putExact_spec hr named fuel
        (slotOf (fieldHash (recHi b m.toUSize) (field (recLo b m.toUSize)))) s with e | ⟨new, keep⟩
    · exact .inl e
    rcases inv with rfl | inv
    · left
      exact putExact_empty ..
    · right
      intro r hr hc
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr | rfl
      · obtain ⟨v, nv, rv⟩ := inv r hr hc
        exact ⟨v, nv, keep _ _ _ rv⟩
      · exact new
  · rename_i nz
    refine inv.imp_right fun inv r hr hc => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr | rfl
    · exact inv r hr hc
    · exact absurd hc nz

/-- A value met on a probe sequence is a nonzero slot of the table. -/
theorem Reach.slot {slots : Array Nat} {mask : USize} {v : UInt64} :
    ∀ {n : Nat} {i : USize}, Reach slots mask v n i →
      ∃ j : USize, j.toNat < slots.size ∧ word slots j = v ∧ v ≠ 0
  | 0, _, r => r.elim
  | n+1, i, ⟨hs, ne, r⟩ => by
    rcases r with e | r
    · refine ⟨i &&& mask, usize_lt hs, ?_, e ▸ ne⟩
      unfold word
      rw [dite_eq_left hs, e]
    · exact Reach.slot r

/-- The check reads only the eight fields of each word. -/
theorem related_congr {masks : Array Nat} {x x' y y' : UInt64}
    (hx : fieldsEq x (field x') = true) (hy : fieldsEq y (field y') = true) :
    related masks x y = related masks x' y' := by
  simp only [fieldsEq, Bool.and_eq_true, beq_iff_eq] at hx hy
  obtain ⟨⟨⟨⟨⟨⟨⟨x0, x1⟩, x2⟩, x3⟩, x4⟩, x5⟩, x6⟩, x7⟩ := hx
  obtain ⟨⟨⟨⟨⟨⟨⟨y0, y1⟩, y2⟩, y3⟩, y4⟩, y5⟩, y6⟩, y7⟩ := hy
  simp only [related, x0, x1, x2, x3, x4, x5, x6, x7, y0, y1, y2, y3, y4, y5, y6, y7]

theorem missing_spec {b slots : Array Nat} {mask : USize} {hi : UInt64} {f : UInt64 → UInt64}
    {h v : UInt64} (named : NamesE b hi f h v) :
    ∀ {n : Nat} {i : USize}, Reach slots mask v n i → missing b slots mask hi f h n i = false
  | 0, _, r => r.elim
  | n+1, i, ⟨hs, ne, r⟩ => by
    unfold missing
    rw [dite_eq_left hs]
    dsimp only
    simp only [ne, ↓reduceIte]
    split
    · rfl
    · rename_i no
      rcases r with e | r
      · rw [e, named.1, named.2.1, named.2.2] at no
        simp at no
      · exact missing_spec named r

private theorem missing_empty (b : Array Nat) (mask : USize) (hi : UInt64) (f : UInt64 → UInt64)
    (h : UInt64) (i : USize) : ∀ n, missing b #[] mask hi f h n i = false
  | 0 => rfl
  | n+1 => by
    unfold missing
    split
    · rename_i h
      exact absurd (usize_lt h) (Nat.not_lt_zero _)
    · rfl

/-! ### Mask bits and their inverse table -/

private theorem and_bit {a b : UInt64} {n : Nat} (h : (a &&& b).toNat.testBit n = true) :
    a.toNat.testBit n = true ∧ b.toNat.testBit n = true := by
  rw [UInt64.toNat_and, Nat.testBit_and, Bool.and_eq_true] at h
  exact h

private theorem exists_bit {a : UInt64} (h : a ≠ 0) : ∃ n < 64, a.toNat.testBit n = true := by
  have ne : a.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp (by rw [e]; rfl))
  obtain ⟨n, hn⟩ := Nat.exists_testBit_of_ne_zero ne
  refine ⟨n, ?_, hn⟩
  by_contra big
  have lt : a.toNat < 2^n :=
    Nat.lt_of_lt_of_le a.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.testBit_lt_two_pow lt] at hn
  exact Bool.noConfusion hn

private theorem test_bit {a0 a1 a2 a3 a4 a5 a6 a7 : UInt64}
    (h : (if a0 &&& a1 &&& a2 = 0 then false else
      a0 &&& a1 &&& a2 &&& a3 &&& a4 &&& a5 &&& a6 &&& a7 != 0) = true) :
    ∃ n < 64, a0.toNat.testBit n = true ∧ a1.toNat.testBit n = true ∧ a2.toNat.testBit n = true ∧
      a3.toNat.testBit n = true ∧ a4.toNat.testBit n = true ∧ a5.toNat.testBit n = true ∧
      a6.toNat.testBit n = true ∧ a7.toNat.testBit n = true := by
  split at h
  · exact Bool.noConfusion h
  · obtain ⟨n, hn, b⟩ := exists_bit (bne_iff_ne.mp h)
    obtain ⟨b, b7⟩ := and_bit b
    obtain ⟨b, b6⟩ := and_bit b
    obtain ⟨b, b5⟩ := and_bit b
    obtain ⟨b, b4⟩ := and_bit b
    obtain ⟨b, b3⟩ := and_bit b
    obtain ⟨b, b2⟩ := and_bit b
    obtain ⟨b0, b1⟩ := and_bit b
    exact ⟨n, hn, b0, b1, b2, b3, b4, b5, b6, b7⟩

theorem bit_of_related {masks : Array Nat} {x y : UInt64} (h : related masks x y = true) :
    ∃ w < 4, ∃ n < 64, ∀ j : Fin 8,
      maskBit masks (field x j.val.toUInt64) (field y j.val.toUInt64) w n = true := by
  unfold related at h
  simp only [Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · obtain ⟨n, hn, b0, b1, b2, b3, b4, b5, b6, b7⟩ := test_bit h
    exact ⟨0, by decide, n, hn, fun j => by
      fin_cases j
      exacts [b0, b1, b2, b3, b4, b5, b6, b7]⟩
  · obtain ⟨n, hn, b0, b1, b2, b3, b4, b5, b6, b7⟩ := test_bit h
    exact ⟨1, by decide, n, hn, fun j => by
      fin_cases j
      exacts [b0, b1, b2, b3, b4, b5, b6, b7]⟩
  · obtain ⟨n, hn, b0, b1, b2, b3, b4, b5, b6, b7⟩ := test_bit h
    exact ⟨2, by decide, n, hn, fun j => by
      fin_cases j
      exacts [b0, b1, b2, b3, b4, b5, b6, b7]⟩
  · obtain ⟨n, hn, b0, b1, b2, b3, b4, b5, b6, b7⟩ := test_bit h
    exact ⟨3, by decide, n, hn, fun j => by
      fin_cases j
      exacts [b0, b1, b2, b3, b4, b5, b6, b7]⟩

theorem field_lt (x j : UInt64) : (field x j).toNat < 64 := by
  unfold field
  rw [UInt64.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem wanted_eq {masks : Array Nat} {inv : ByteArray} (ok : invOk masks inv = true) {w n : Nat}
    (hw : w < 4) (hn : n < 64) {x y j : UInt64} (bit : maskBit masks (field x j) (field y j) w n = true) :
    wanted inv w n y j = field x j := by
  have e := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok w
    (List.mem_range.mpr hw)) n (List.mem_range.mpr hn)) _ (List.mem_range.mpr (field_lt y j))) _
    (List.mem_range.mpr (field_lt x j))
  rw [toUInt64_toNat, toUInt64_toNat, bit] at e
  simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at e
  unfold wanted
  rw [e, toUInt64_toNat]

theorem imagesAbsent_spec {masks : Array Nat} {inv : ByteArray} (hinv : invOk masks inv = true)
    {b E : Array Nat} {mask : USize} {hi x lo : UInt64}
    (stored : E = #[] ∨ ∃ v, NamesE b hi (field x) (fieldHash hi (field x)) v ∧
      Reach E mask v fuel (slotOf (fieldHash hi (field x))))
    (pass : imagesAbsent b E inv mask hi lo = true) : related masks x lo = false := by
  cases rel : related masks x lo
  · rfl
  obtain ⟨w, hw, n, hn, bits⟩ := bit_of_related rel
  have hf : ∀ j : Fin 8, wanted inv w n lo j.val.toUInt64 = field x j.val.toUInt64 :=
    fun j => wanted_eq hinv hw hn (bits j)
  have look := every_spec (every_spec pass w (Nat.zero_le _) (by omega)) n (Nat.zero_le _) (by omega)
  have h0 : wanted inv w n lo 0 = field x 0 := hf 0
  have h1 : wanted inv w n lo 1 = field x 1 := hf 1
  have h2 : wanted inv w n lo 2 = field x 2 := hf 2
  have h3 : wanted inv w n lo 3 = field x 3 := hf 3
  have h4 : wanted inv w n lo 4 = field x 4 := hf 4
  have h5 : wanted inv w n lo 5 = field x 5 := hf 5
  have h6 : wanted inv w n lo 6 = field x 6 := hf 6
  have h7 : wanted inv w n lo 7 = field x 7 := hf 7
  have small : ∀ j : UInt64, field x j < 64 := fun j =>
    UInt64.lt_iff_toNat_lt.mpr (field_lt x j)
  dsimp only at look
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, small, decide_true, Bool.and_self, ↓reduceIte] at look
  rcases stored with rfl | ⟨v, named, reach⟩
  · rw [missing_empty] at look
    exact Bool.noConfusion look
  rw [fieldHash_congr hf] at look
  have named' : NamesE b hi (wanted inv w n lo) (fieldHash hi (field x)) v :=
    ⟨named.1, named.2.1, by rw [fieldsEq_congr hf]; exact named.2.2⟩
  rw [missing_spec named' reach] at look
  exact Bool.noConfusion look

/-! ### Groups and the join -/

theorem groupCheck_spec {masks : Array Nat} {ms : Array (Array Nat)} {k : USize} {lo : UInt64}
    {big : Unit → Bool} (pass : groupCheck masks ms k lo big = true) {m : Array Nat}
    (hm : ms[k.toNat]? = some m) {x : Nat} (mem : x ∈ m) :
    related masks x.toUInt64 lo = false ∨ big () = true := by
  unfold groupCheck at pass
  split at pass
  · rename_i hk
    have e : ms.uget k (usize_lt hk) = m := by
      rw [Array.getElem?_eq_getElem (usize_lt hk)] at hm
      exact Option.some.inj hm
    rw [e] at pass
    dsimp only at pass
    split at pass
    · left
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp mem
      simpa using Array.all_eq_true.mp pass i hi
    · exact .inr pass
  · exact Bool.noConfusion pass

theorem clear_spec {G : Groups} {masks : Array Nat} {mask : USize} {hi lo h v : UInt64}
    {big : Unit → Bool}
    (tag : sameTag h v = true) (partner : word G.heads (recordOf v) ^^^ hi = color)
    {m : Array Nat} (hm : G.members[(recordOf v).toNat]? = some m) {x : Nat} (mem : x ∈ m) :
    ∀ {n : Nat} {i : USize}, clear G masks mask hi lo h big n i = true → Reach G.slots mask v n i →
      related masks x.toUInt64 lo = false ∨ big () = true
  | 0, _, _, r => r.elim
  | n+1, i, pass, ⟨hs, ne, r⟩ => by
    unfold clear at pass
    rw [dite_eq_left hs] at pass
    dsimp only at pass
    simp only [ne, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at pass
    rcases r with e | r
    · rcases pass.1 with no | yes
      · rw [e, tag, partner] at no
        simp at no
      · rw [e] at yes
        exact groupCheck_spec yes hm mem
    · exact clear_spec tag partner hm mem pass.2 r

theorem clear_failed {G : Groups} (e : G.slots = #[]) (masks : Array Nat) (mask : USize)
    (hi lo h : UInt64) (big : Unit → Bool) (i : USize) : ∀ n, clear G masks mask hi lo h big n i = false
  | 0 => rfl
  | n+1 => by
    unfold clear
    split
    · rename_i hs
      rw [e] at hs
      exact absurd (usize_lt hs) (Nat.not_lt_zero _)
    · rfl

theorem fullPass_spec {masks b : Array Nat} {inv : ByteArray} (hinv : invOk masks inv = true)
    {size : Nat} (pass : fullPass masks inv b size = true)
    {r s : Nat} (hr : r < b.size/2) (hs : s < b.size/2) (zero : recHi b r.toUSize &&& color = 0)
    (one : recHi b s.toUSize &&& color ≠ 0)
    (hi : recHi b r.toUSize ^^^ recHi b s.toUSize = color) :
    related masks (recLo b r.toUSize) (recLo b s.toUSize) = false := by
  unfold fullPass at pass
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at pass
  obtain ⟨⟨⟨hn, hE⟩, hF⟩, pass⟩ := pass
  generalize hEdef : putAll b (size-1).toUSize (fun hi => hi &&& color == 0) (b.size/2)
    (Array.replicate size 0) = E at hE pass
  generalize hFdef : putAll b (size-1).toUSize (fun hi => hi &&& color != 0) (b.size/2)
    (Array.replicate size 0) = F at hF pass
  -- the distinct record of color one standing for s
  rcases putAll_spec (b := b) (mask := (size-1).toUSize) (pick := fun hi => hi &&& color != 0)
      (n := b.size/2) (by omega) (Array.replicate size 0) with fail | exF
  · rw [hFdef] at fail
    exact absurd fail (by intro e; exact hF (by rw [e]; rfl))
  obtain ⟨v1, ⟨_, s1, s2⟩, reach1⟩ := exF s hs (by simpa using one)
  rw [hFdef] at reach1
  obtain ⟨j, hj, wj, nz⟩ := reach1.slot
  have look := every_spec pass j.toNat (Nat.zero_le _) (by omega)
  have jj : j.toNat.toUSize = j := USize.ofNat_toNat
  rw [jj, wj] at look
  simp only [nz, ↓reduceIte] at look
  -- the distinct record of color zero standing for r
  rcases putAll_spec (b := b) (mask := (size-1).toUSize) (pick := fun hi => hi &&& color == 0)
      (n := b.size/2) (by omega) (Array.replicate size 0) with fail | exE
  · rw [hEdef] at fail
    exact absurd fail (by intro e; exact hE (by rw [e]; rfl))
  have stored := exE r hr (by simpa using zero)
  rw [hEdef] at stored
  obtain ⟨v0, ⟨_, r1, r2⟩, reach0⟩ := stored
  obtain ⟨i, hi', wi, nz0⟩ := reach0.slot
  have e : recHi b r.toUSize = recHi b s.toUSize ^^^ color := by
    rw [← hi, UInt64.xor_comm (recHi b r.toUSize), ← UInt64.xor_assoc, UInt64.xor_self,
      UInt64.zero_xor]
  have hash : keyHash (recHi b r.toUSize) = keyHash (recHi b s.toUSize) := by
    have : recHi b r.toUSize ||| color = recHi b s.toUSize ||| color := by
      rw [e]
      apply UInt64.toBitVec_inj.mp
      ext i
      simp
      cases (recHi b s.toUSize).toBitVec[i] <;> cases color.toBitVec[i] <;> rfl
    rw [keyHash, this, ← keyHash]
  rcases storeSlots_spec (b := b) (E := E) (mask := (size-1).toUSize) (size := E.size)
      ⟨Array.replicate size 0, #[], #[]⟩ ⟨rfl, by simp⟩ with fail | st
  · rw [clear_failed fail] at look
    exact Bool.noConfusion look
  have ii : i.toNat.toUSize = i := USize.ofNat_toNat
  have st := st i.toNat hi' (by rw [ii, wi]; exact nz0)
  rw [ii, wi] at st
  obtain ⟨v, tag, reach, _, e1, m, hm, mem⟩ := st
  rw [r1, hash, ← s1] at tag reach
  have partner : word (storeSlots b E (size-1).toUSize E.size ⟨Array.replicate size 0, #[], #[]⟩).heads
      (recordOf v) ^^^ recHi b (recordOf v1) = color := by
    rw [e1, r1, s1]
    exact hi
  rcases clear_spec tag partner hm mem look reach with done | big
  · rw [toUInt64_toNat] at done
    rwa [related_congr r2 s2] at done
  · rw [s1, ← e] at big
    have ex := exE r hr (by simpa using zero)
    rw [hEdef] at ex
    have := imagesAbsent_spec hinv (x := recLo b r.toUSize) (.inr ex) big
    rwa [related_congr (fieldsEq_self _) s2] at this

theorem binPass_spec {masks b : Array Nat} {inv : ByteArray} (hinv : invOk masks inv = true)
    {size : Nat} (pass : binPass masks inv b size = true)
    {r s : Nat} (hr : r < b.size/2) (hs : s < b.size/2) (zero : recHi b r.toUSize &&& color = 0)
    (one : recHi b s.toUSize &&& color ≠ 0)
    (hi : recHi b r.toUSize ^^^ recHi b s.toUSize = color) :
    related masks (recLo b r.toUSize) (recLo b s.toUSize) = false := by
  rcases Bool.or_eq_true .. |>.mp pass with pass | pass
  · exact quickPass_spec pass hr hs zero one hi
  · exact fullPass_spec hinv pass hr hs zero one hi

theorem binPass_size {masks b : Array Nat} {inv : ByteArray} {size : Nat}
    (pass : binPass masks inv b size = true) : b.size < 4294967295 := by
  rcases Bool.or_eq_true .. |>.mp pass with pass | pass
  · simp only [quickPass, Bool.and_eq_true, decide_eq_true_eq] at pass
    exact pass.1
  · simp only [fullPass, Bool.and_eq_true, decide_eq_true_eq] at pass
    exact pass.1.1.1

/-! ### Bins -/

private theorem two_mul_usize {r : Nat} (h : 2*r+1 < 4294967296) :
    2 * r.toUSize = (2*r).toUSize ∧ 2 * r.toUSize + 1 = (2*r+1).toUSize := by
  have two : (2 : USize) = (2 : Nat).toUSize := rfl
  have one : (1 : USize) = (1 : Nat).toUSize := rfl
  have pl := System.Platform.numBits_eq
  have e : 2 * r.toUSize = (2*r).toUSize := by
    apply USize.toNat_inj.mp
    rw [USize.toNat_mul, two, usz (by omega), usz (by omega), usz (by omega)]
    rcases pl with e | e <;> rw [e] <;> omega
  refine ⟨e, ?_⟩
  apply USize.toNat_inj.mp
  rw [USize.toNat_add, e, one, usz (by omega), usz (by omega), usz (by omega)]
  rcases pl with e | e <;> rw [e] <;> omega

/-- Record r of the array is the key k. -/
def IsRecord (b : Array Nat) (r : Nat) (k : Key) : Prop :=
  b[2*r]? = some k.hi.toNat ∧ b[2*r+1]? = some k.lo.toNat

theorem IsRecord.read {b : Array Nat} {r : Nat} {k : Key} (h : IsRecord b r k)
    (hs : b.size < 4294967295) : r < b.size/2 ∧ recHi b r.toUSize = k.hi ∧ recLo b r.toUSize = k.lo := by
  obtain ⟨h1, e1⟩ := Array.getElem?_eq_some_iff.mp h.1
  obtain ⟨h2, e2⟩ := Array.getElem?_eq_some_iff.mp h.2
  obtain ⟨t1, t2⟩ := two_mul_usize (r := r) (by omega)
  refine ⟨by omega, ?_, ?_⟩
  · rw [recHi, t1, word_get h1 hs, e1, toUInt64_toNat]
  · rw [recLo, t2, word_get h2 hs, e2, toUInt64_toNat]

/-- The key was emitted into its bin. -/
def Holds (shift : UInt64) (bins : Bins) (k : Key) : Prop :=
  ∃ b r, bins[(keyHash k.hi >>> shift).toUSize.toNat]? = some b ∧ IsRecord b r k

/-- Failure, or whole records in every bin. -/
def Whole (bins : Bins) : Prop := ∀ (i : Nat) (b : Array Nat), bins[i]? = some b → b.size % 2 = 0

private theorem reset_bin (bins : Bins) (i : USize) (hn : i.toNat < bins.size) {v : Array Nat}
    (h : i.toNat < (bins.uset i #[] hn).size) :
    (bins.uset i #[] hn).uset i v h = bins.set i.toNat v hn := by
  simp [Array.uset]

theorem emit_spec (shift : UInt64) (bins : Bins) (k : Key) (whole : Whole bins) :
    emit shift bins k = #[] ∨ ((emit shift bins k).size = bins.size ∧ Whole (emit shift bins k) ∧
      Holds shift (emit shift bins k) k ∧
      ∀ k', Holds shift bins k' → Holds shift (emit shift bins k) k') := by
  unfold emit
  dsimp only
  split
  swap
  · exact .inl rfl
  rename_i h
  right
  have hn := usize_lt h
  rw [reset_bin bins _ hn]
  have hb : bins[(keyHash k.hi >>> shift).toUSize.toNat]? =
    some (bins.uget (keyHash k.hi >>> shift).toUSize hn) := Array.getElem?_eq_getElem hn
  generalize bins.uget _ _ = b at hb ⊢
  clear h
  revert hn hb
  generalize hi : (keyHash k.hi >>> shift).toUSize = i
  intro hn hb
  have even := whole _ _ hb
  have at_i : (bins.set i.toNat ((b.push k.hi.toNat).push k.lo.toNat) hn)[i.toNat]? =
      some ((b.push k.hi.toNat).push k.lo.toNat) := by simp [hn]
  have at_j {j : Nat} (hj : i.toNat ≠ j) :
      (bins.set i.toNat ((b.push k.hi.toNat).push k.lo.toNat) hn)[j]? = bins[j]? := by
    simp [hj]
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro j c hc
    by_cases hj : i.toNat = j
    · subst hj
      rw [at_i] at hc
      obtain rfl := Option.some.inj hc
      simp only [Array.size_push]
      omega
    · rw [at_j hj] at hc
      exact whole _ _ hc
  · refine ⟨_, b.size/2, by rw [hi]; exact at_i, ?_, ?_⟩
    · rw [show 2 * (b.size/2) = b.size by omega]
      rw [Array.getElem?_push, Array.getElem?_push, Array.size_push, ite_eq_right (by omega),
        ite_eq_left rfl]
    · rw [show 2 * (b.size/2) + 1 = b.size + 1 by omega]
      rw [Array.getElem?_push, Array.size_push, ite_eq_left rfl]
  · rintro k' ⟨c, r, hc, h1, h2⟩
    by_cases hj : i.toNat = (keyHash k'.hi >>> shift).toUSize.toNat
    · rw [← hj, hb] at hc
      obtain rfl := Option.some.inj hc
      have l1 := (Array.getElem?_eq_some_iff.mp h1).1
      have l2 := (Array.getElem?_eq_some_iff.mp h2).1
      refine ⟨_, r, by rw [← hj]; exact at_i, ?_, ?_⟩
      · rw [← h1, Array.getElem?_push, Array.getElem?_push, Array.size_push]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [← h2, Array.getElem?_push, Array.getElem?_push, Array.size_push]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · exact ⟨c, r, by rw [at_j hj]; exact hc, h1, h2⟩

/-- No two emitted keys of opposite colors are related. -/
theorem bins_clear {shift : UInt64} {bins : Bins} {masks : Array Nat} {inv : ByteArray}
    (hinv : invOk masks inv = true) {size : Array Nat → Nat}
    (pass : bins.all (fun b => binPass masks inv b (size b)) = true) {x y : Key}
    (hx : Holds shift bins x) (hy : Holds shift bins y) (zero : x.hi &&& color = 0)
    (one : y.hi &&& color ≠ 0) (hi : x.hi ^^^ y.hi = color) : related masks x.lo y.lo = false := by
  have hash : keyHash x.hi = keyHash y.hi := by
    have e : x.hi = y.hi ^^^ color := by
      rw [← hi, UInt64.xor_comm x.hi, ← UInt64.xor_assoc, UInt64.xor_self, UInt64.zero_xor]
    have : x.hi ||| color = y.hi ||| color := by
      rw [e]
      apply UInt64.toBitVec_inj.mp
      ext i
      simp
      cases y.hi.toBitVec[i] <;> cases color.toBitVec[i] <;> rfl
    rw [keyHash, this, ← keyHash]
  obtain ⟨b, r, hb, hr⟩ := hx
  obtain ⟨c, s, hc, hs⟩ := hy
  rw [hash, hc] at hb
  obtain rfl := Option.some.inj hb
  obtain ⟨hl, e⟩ := Array.getElem?_eq_some_iff.mp hc
  have p := Array.all_eq_true.mp pass _ hl
  rw [e] at p
  have small := binPass_size p
  obtain ⟨r1, r2, r3⟩ := hr.read small
  obtain ⟨s1, s2, s3⟩ := hs.read small
  have := binPass_spec hinv p r1 s1 (by rw [r2]; exact zero) (by rw [s2]; exact one) (by rw [r2, s2]; exact hi)
  rwa [r3, s3] at this

/-! ### Exclusive or over the labels -/

/-- Words under exclusive or, to use finite sums. -/
@[ext] structure XWord where
  val : UInt64

instance : Add XWord := ⟨fun a b => ⟨a.val ^^^ b.val⟩⟩
instance : Zero XWord := ⟨⟨0⟩⟩

theorem XWord.val_add (a b : XWord) : (a + b).val = a.val ^^^ b.val := rfl
theorem XWord.val_zero : (0 : XWord).val = 0 := rfl

instance : AddCommMonoid XWord where
  add_assoc a b c := XWord.ext (UInt64.xor_assoc ..)
  zero_add a := XWord.ext UInt64.zero_xor
  add_zero a := XWord.ext UInt64.xor_zero
  add_comm a b := XWord.ext (UInt64.xor_comm ..)
  nsmul := nsmulRec

/-- The exclusive or of sixteen words. -/
def xsum (f : Label → UInt64) : UInt64 := (∑ i, (⟨f i⟩ : XWord)).val

theorem xsum_xor (f g : Label → UInt64) : xsum (fun i => f i ^^^ g i) = xsum f ^^^ xsum g :=
  congrArg XWord.val (Finset.sum_add_distrib (f := fun i => (⟨f i⟩ : XWord)) (g := fun i => ⟨g i⟩))

theorem xsum_perm (e : Label ≃ Label) (f : Label → UInt64) : xsum (fun i => f (e i)) = xsum f :=
  congrArg XWord.val (Equiv.sum_comp e fun i => (⟨f i⟩ : XWord))

theorem xsum_eq (f : Label → UInt64) : xsum f =
    f 0 ^^^ f 1 ^^^ f 2 ^^^ f 3 ^^^ f 4 ^^^ f 5 ^^^ f 6 ^^^ f 7 ^^^
    f 8 ^^^ f 9 ^^^ f 10 ^^^ f 11 ^^^ f 12 ^^^ f 13 ^^^ f 14 ^^^ f 15 := by
  unfold xsum
  simp only [Fin.sum_univ_castSucc, Finset.univ_eq_empty, Finset.sum_empty, XWord.val_add,
    XWord.val_zero, UInt64.zero_xor]
  rfl

/-- Terms that agree on the two labels of each pair cancel. -/
theorem xsum_pairs {m : Label → Label} (inv : ∀ i, m (m i) = i) (ne : ∀ i, m i ≠ i)
    {f : Label → UInt64} (same : ∀ i, f (m i) = f i) : xsum f = 0 := by
  refine congrArg XWord.val (Finset.sum_involution (fun i _ => m i) ?_ (fun i _ _ => ne i)
    (fun _ _ => Finset.mem_univ _) (fun i _ => inv i))
  intro i _
  apply XWord.ext
  rw [XWord.val_add, same]
  exact UInt64.xor_self

/-- Choosing one end of every opposite pair sums a symmetric function over
the eight lower positions, whatever the choice. -/
theorem xsum_choice {m : Label → Bool} (hm : ∀ p, m (opp p) = !m p) {f : Label → UInt64}
    (same : ∀ p, f (opp p) = f p) : xsum (fun p => if m p then f p else 0) =
      f 0 ^^^ f 1 ^^^ f 2 ^^^ f 3 ^^^ f 4 ^^^ f 5 ^^^ f 6 ^^^ f 7 := by
  have pair (p : Label) : f p = (if m p then f p else 0) ^^^ (if m (opp p) then f (opp p) else 0) := by
    rw [hm, same]
    cases m p <;> simp
  have e0 := pair 0
  have e1 := pair 1
  have e2 := pair 2
  have e3 := pair 3
  have e4 := pair 4
  have e5 := pair 5
  have e6 := pair 6
  have e7 := pair 7
  rw [show opp 0 = 15 from rfl] at e0
  rw [show opp 1 = 14 from rfl] at e1
  rw [show opp 2 = 13 from rfl] at e2
  rw [show opp 3 = 12 from rfl] at e3
  rw [show opp 4 = 11 from rfl] at e4
  rw [show opp 5 = 10 from rfl] at e5
  rw [show opp 6 = 9 from rfl] at e6
  rw [show opp 7 = 8 from rfl] at e7
  generalize hg : (fun p => if m p then f p else 0) = g
  have hp (p : Label) : (if m p then f p else 0) = g p := congrFun hg p
  rw [hp, hp] at e0 e1 e2 e3 e4 e5 e6 e7
  rw [xsum_eq, e0, e1, e2, e3, e4, e5, e6, e7]
  ac_rfl

/-! ### Matching records have matching keys -/

/-- The position and first two axes of label h, for a map of sites. -/
def spot (g : Site → Site) (h : Label) : Label := ⟨(g ⟨4 * h.val, by omega⟩).val / 4, by omega⟩
def axis0 (g : Site → Site) (h : Label) : Nat := (g ⟨4 * h.val, by omega⟩).val % 4
def axis1 (g : Site → Site) (h : Label) : Nat := (g ⟨4 * h.val + 1, by omega⟩).val % 4

def recKey (c : Cell) (g : Site → Site) : Key where
  hi := xsum fun h => (part c h (spot g h) (axis0 g h) (axis1 g h)).hi
  lo := xsum fun h => (part c h (spot g h) (axis0 g h) (axis1 g h)).lo

/-- The sum of any contributions of the labels. -/
def sumKey (P : Label → Label → Nat → Nat → Key) (g : Site → Site) : Key where
  hi := xsum fun h => (P h (spot g h) (axis0 g h) (axis1 g h)).hi
  lo := xsum fun h => (P h (spot g h) (axis0 g h) (axis1 g h)).lo

structure InCell (c : Cell) (g : Site → Site) : Prop where
  color : ∀ h, c.colors.get h = (oddIdx (spot g h) ^^ oddIdx (spot g 15))
  mate : ∀ h, spot g (c.partners.get h) = opp (spot g h)
  bij : Function.Bijective (spot g)

theorem opp_opp (p : Label) : opp (opp p) = p := by revert p; decide
theorem opp_ne (p : Label) : opp p ≠ p := by revert p; decide
theorem odd_opp (p : Label) : oddIdx (opp p) = oddIdx p := by revert p; decide

namespace InCell
variable {c : Cell} {g : Site → Site} (hg : InCell c g)
include hg

theorem inv (h : Label) : c.partners.get (c.partners.get h) = h :=
  hg.bij.1 (by rw [hg.mate, hg.mate, opp_opp])

theorem ne (h : Label) : c.partners.get h ≠ h := fun e => opp_ne _ ((hg.mate h).symm.trans (by rw [e]))

theorem low_mate (h : Label) : isLow c (c.partners.get h) = !isLow c h := by
  have n : (c.partners.get h).val ≠ h.val := fun e => hg.ne h (Fin.ext e)
  unfold isLow
  rw [hg.inv]
  by_cases l : h.val < (c.partners.get h).val
  · simp [l, Nat.not_lt.mpr (Nat.le_of_lt l)]
  · simp [l, show (c.partners.get h).val < h.val by omega]

theorem slot_mate (h : Label) : slotIn c (c.partners.get h) = slotIn c h := by
  have n : (c.partners.get h).val ≠ h.val := fun e => hg.ne h (Fin.ext e)
  unfold slotIn
  rw [hg.inv]
  by_cases l : h.val < (c.partners.get h).val
  · rw [ite_eq_left l, ite_eq_right (by omega)]
  · rw [ite_eq_right l, ite_eq_left (by omega)]

end InCell

private theorem xor_axes : ∀ a b k : Fin 4,
    (((a.val ^^^ k.val) ^^^ (b.val ^^^ k.val)) = (a.val ^^^ b.val)) ∧
    (a.val ^^^ k.val).toUInt64 = a.val.toUInt64 ^^^ k.val.toUInt64 ∧
    (a.val ^^^ k.val) < 4 := by decide +kernel

/-- What a check of a target image provides. -/
structure Twists (r : Row) : Prop where
  mate : ∀ p, posIdx r (opp p) = opp (posIdx r p)
  same : ∀ p, twist r (opp p) = twist r p
  sites : ∀ (p : Label) (a : Fin 4), (r.get ⟨4 * p.val + a.val, by omega⟩).val =
    4 * (posIdx r p).val + (a.val ^^^ twist r p)
  cross : ∀ o, crossing r o 0 ^^^ crossing r o 1 ^^^ crossing r o 2 ^^^
    crossing r o 3 ^^^ crossing r o 4 ^^^ crossing r o 5 ^^^ crossing r o 6 ^^^
    crossing r o 7 = STM17.Antipodal.color

theorem twistOk_spec {r : Row} (h : twistOk r = true) : Twists r := by
  simp only [twistOk, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    beq_iff_eq] at h
  refine ⟨fun p => (h.1 p).1.1, fun p => (h.1 p).1.2, fun p a => (h.1 p).2 a, fun o => h.2 o ?_⟩
  cases o <;> simp

theorem twist_lt (r : Row) (p : Label) : twist r p < 4 := Nat.mod_lt _ (by decide)

section Left
variable {r : Row} {g : Site → Site} (tw : Twists r)
include tw

theorem spot_left (h : Label) : spot (r.get ∘ g) h = posIdx r (spot g h) := by
  apply Fin.ext
  have s := tw.sites (spot g h) ⟨axis0 g h, Nat.mod_lt _ (by decide)⟩
  have e : (⟨4 * (spot g h).val + axis0 g h, by unfold axis0; omega⟩ : Site) = g ⟨4 * h.val, by omega⟩ := by
    apply Fin.ext
    simp only [spot, axis0]
    omega
  have lt := (xor_axes ⟨axis0 g h, Nat.mod_lt _ (by decide)⟩ 0 ⟨_, twist_lt r (spot g h)⟩).2.2
  simp only [e] at s lt
  simp only [spot, Function.comp_apply] at s lt ⊢
  omega

theorem axis0_left (h : Label) : axis0 (r.get ∘ g) h = axis0 g h ^^^ twist r (spot g h) := by
  have s := tw.sites (spot g h) ⟨axis0 g h, Nat.mod_lt _ (by decide)⟩
  have e : (⟨4 * (spot g h).val + axis0 g h, by unfold axis0; omega⟩ : Site) = g ⟨4 * h.val, by omega⟩ := by
    apply Fin.ext
    simp only [spot, axis0]
    omega
  have lt := (xor_axes ⟨axis0 g h, Nat.mod_lt _ (by decide)⟩ 0 ⟨_, twist_lt r (spot g h)⟩).2.2
  simp only [e] at s lt
  rw [axis0, Function.comp_apply, s]
  omega

theorem axis1_left (h : Label) (rigid : (g ⟨4 * h.val + 1, by omega⟩).val / 4 = (spot g h).val) :
    axis1 (r.get ∘ g) h = axis1 g h ^^^ twist r (spot g h) := by
  have s := tw.sites (spot g h) ⟨axis1 g h, Nat.mod_lt _ (by decide)⟩
  have e : (⟨4 * (spot g h).val + axis1 g h, by unfold axis1; omega⟩ : Site) =
      g ⟨4 * h.val + 1, by omega⟩ := by
    apply Fin.ext
    simp only [axis1]
    omega
  have lt := (xor_axes ⟨axis1 g h, Nat.mod_lt _ (by decide)⟩ 0 ⟨_, twist_lt r (spot g h)⟩).2.2
  simp only [e] at s lt
  rw [axis1, Function.comp_apply, s]
  omega

theorem crossing_opp (o : Bool) (p : Label) : crossing r o (opp p) = crossing r o p := by
  unfold crossing
  rw [tw.mate, odd_opp]
  have flip8 : ∀ q : Label, decide ((opp q).val < 8) = !decide (q.val < 8) := by decide
  rw [flip8, flip8]
  cases decide ((posIdx r p).val < 8) <;> cases decide (p.val < 8) <;> rfl

end Left

theorem hi_match {c : Cell} {r : Row} {g : Site → Site} (tw : Twists r) (hg : InCell c g)
    (rigid : ∀ h : Label, (g ⟨4 * h.val + 1, by omega⟩).val / 4 = (spot g h).val) :
    (recKey c (r.get ∘ g)).hi ^^^ (recKey c g).hi = color := by
  simp only [recKey]
  rw [← xsum_xor]
  have term (h : Label) :
      (part c h (spot (r.get ∘ g) h) (axis0 (r.get ∘ g) h) (axis1 (r.get ∘ g) h)).hi ^^^
        (part c h (spot g h) (axis0 g h) (axis1 g h)).hi =
      ((twist r (spot g h)).toUInt64 <<< (32 + 2 * slotIn c h).toUInt64) ^^^
        (if isLow c h then crossing r (oddIdx (spot g 15)) (spot g h) else 0) := by
    rw [spot_left tw, axis0_left tw, axis1_left tw h (rigid h)]
    obtain ⟨e1, e2, -⟩ := xor_axes ⟨axis0 g h, Nat.mod_lt _ (by decide)⟩
      ⟨axis1 g h, Nat.mod_lt _ (by decide)⟩ ⟨_, twist_lt r (spot g h)⟩
    simp only at e1 e2
    simp only [part]
    rw [e1, e2, UInt64.shiftLeft_xor, crossing, ← hg.color]
    generalize (axis0 g h ^^^ axis1 g h).toUInt64 <<< (2 * h.val).toUInt64 = A
    generalize (axis0 g h).toUInt64 <<< (32 + 2 * slotIn c h).toUInt64 = B
    generalize (twist r (spot g h)).toUInt64 <<< (32 + 2 * slotIn c h).toUInt64 = K
    generalize sign (c.colors.get h) = S
    have cancel (X Y : UInt64) : (A ^^^ (B ^^^ K) ^^^ X) ^^^ (A ^^^ B ^^^ Y) = K ^^^ (X ^^^ Y) := by
      calc _ = (A ^^^ A) ^^^ (B ^^^ B) ^^^ (K ^^^ (X ^^^ Y)) := by ac_rfl
        _ = _ := by rw [UInt64.xor_self, UInt64.xor_self, UInt64.zero_xor, UInt64.zero_xor]
    rw [cancel]
    cases isLow c h <;> cases decide ((posIdx r (spot g h)).val < 8) <;>
      cases decide ((spot g h).val < 8) <;> simp
  simp only [term]
  rw [xsum_xor, xsum_pairs hg.inv hg.ne (by
    intro h
    rw [hg.mate, tw.same, hg.slot_mate]), UInt64.zero_xor]
  let e := Equiv.ofBijective _ hg.bij
  have re := xsum_perm e fun p =>
    if isLow c (e.symm p) then crossing r (oddIdx (spot g 15)) p else 0
  simp only [Equiv.symm_apply_apply] at re
  refine re.trans ((xsum_choice (m := fun p => isLow c (e.symm p)) ?_
    (crossing_opp tw _)).trans (tw.cross _))
  intro p
  obtain ⟨h, rfl⟩ := e.surjective p
  have : opp (e h) = e (c.partners.get h) := (hg.mate h).symm
  rw [this, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hg.low_mate]

/-! The low word holds one field for each pair. -/

private theorem field_xor (x y j : UInt64) : field (x ^^^ y) j = field x j ^^^ field y j := by
  unfold field
  rw [UInt64.shiftRight_xor]
  apply UInt64.toBitVec_inj.mp
  ext i
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_xor, BitVec.getElem_and, BitVec.getElem_xor]
  exact Bool.and_xor_distrib_right ..

private theorem field_zero (j : UInt64) : field 0 j = 0 := by
  simp [field]

private theorem field_xsum (f : Label → UInt64) (j : UInt64) :
    field (xsum f) j = xsum fun h => field (f h) j := by
  simp only [xsum_eq, field_xor]

private theorem field_low : ∀ (p : Fin 16) (a : Fin 4) (s j : Fin 8),
    field (lowField p.val a.val <<< (6 * s.val).toUInt64) j.val.toUInt64 =
      if s = j then lowField p.val a.val else 0 := by decide +kernel

theorem slotsOk_spec {c : Cell} (ok : slotsOk c = true) (j : Fin 8) :
    (∀ h, slotIn c h < 8) ∧
    ∃ h, isLow c h = true ∧ slotIn c h = j.val ∧
      ∀ i, isLow c i = true → slotIn c i = j.val → i = h := by
  simp only [slotsOk, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_finRange,
    true_implies, true_and, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at ok
  obtain ⟨h, ⟨low, slot⟩, only⟩ := ok.2 j
  refine ⟨ok.1, h, low, slot, fun i li si => (only i).resolve_left ?_⟩
  simp [li, si]

theorem lo_field {c : Cell} (ok : slotsOk c = true) (g : Site → Site) (j : Fin 8) {h : Label}
    (low : isLow c h = true) (slot : slotIn c h = j.val)
    (only : ∀ i, isLow c i = true → slotIn c i = j.val → i = h) :
    field (recKey c g).lo j.val.toUInt64 = lowField (spot g h).val (axis0 g h) := by
  simp only [recKey, field_xsum]
  have term (i : Label) : field (part c i (spot g i) (axis0 g i) (axis1 g i)).lo j.val.toUInt64 =
      if i = h then lowField (spot g h).val (axis0 g h) else 0 := by
    simp only [part]
    by_cases li : isLow c i = true
    · rw [ite_eq_left li]
      have f := field_low (spot g i) ⟨axis0 g i, Nat.mod_lt _ (by decide)⟩
        ⟨slotIn c i, (slotsOk_spec ok j).1 i⟩ j
      simp only at f
      rw [f]
      by_cases e : i = h
      · subst e
        rw [ite_eq_left rfl, ite_eq_left (Fin.ext slot)]
      · rw [ite_eq_right e, ite_eq_right fun s => e (only i li (congrArg Fin.val s))]
    · rw [ite_eq_right li, field_zero, ite_eq_right fun e : i = h => li (by rw [e]; exact low)]
  simp only [term]
  unfold xsum
  rw [Finset.sum_eq_single h]
  · exact ite_eq_left rfl
  · intro i _ e
    exact XWord.ext (ite_eq_right e)
  · exact fun e => absurd (Finset.mem_univ h) e

private theorem bit_and {a b : UInt64} {n : Nat} (ha : a.toNat.testBit n = true)
    (hb : b.toNat.testBit n = true) : (a &&& b).toNat.testBit n = true := by
  rw [UInt64.toNat_and, Nat.testBit_and, ha, hb]
  rfl

private theorem bit_ne {a : UInt64} {n : Nat} (ha : a.toNat.testBit n = true) : a ≠ 0 := by
  rintro rfl
  simp at ha

theorem related_of_bit {masks : Array Nat} {x y : UInt64} {w : USize} {n : Nat}
    (hw : w ∈ ([0,1,2,3] : List USize))
    (h : ∀ j : Fin 8, (word masks (maskAt (field x j.val.toUInt64) (field y j.val.toUInt64) + w)).toNat.testBit n
      = true) : related masks x y = true := by
  have h0 : (word masks (maskAt (field x 0) (field y 0) + w)).toNat.testBit n = true := h 0
  have h1 : (word masks (maskAt (field x 1) (field y 1) + w)).toNat.testBit n = true := h 1
  have h2 : (word masks (maskAt (field x 2) (field y 2) + w)).toNat.testBit n = true := h 2
  have h3 : (word masks (maskAt (field x 3) (field y 3) + w)).toNat.testBit n = true := h 3
  have h4 : (word masks (maskAt (field x 4) (field y 4) + w)).toNat.testBit n = true := h 4
  have h5 : (word masks (maskAt (field x 5) (field y 5) + w)).toNat.testBit n = true := h 5
  have h6 : (word masks (maskAt (field x 6) (field y 6) + w)).toNat.testBit n = true := h 6
  have h7 : (word masks (maskAt (field x 7) (field y 7) + w)).toNat.testBit n = true := h 7
  have test : (if word masks (maskAt (field x 0) (field y 0) + w) &&&
      word masks (maskAt (field x 1) (field y 1) + w) &&&
      word masks (maskAt (field x 2) (field y 2) + w) = 0 then false else
      word masks (maskAt (field x 0) (field y 0) + w) &&&
      word masks (maskAt (field x 1) (field y 1) + w) &&&
      word masks (maskAt (field x 2) (field y 2) + w) &&&
      word masks (maskAt (field x 3) (field y 3) + w) &&&
      word masks (maskAt (field x 4) (field y 4) + w) &&&
      word masks (maskAt (field x 5) (field y 5) + w) &&&
      word masks (maskAt (field x 6) (field y 6) + w) &&&
      word masks (maskAt (field x 7) (field y 7) + w) != 0) = true := by
    have b := bit_and (bit_and h0 h1) h2
    rw [ite_eq_right (bit_ne b), bne_iff_ne]
    exact bit_ne (bit_and (bit_and (bit_and (bit_and (bit_and b h3) h4) h5) h6) h7)
  unfold related
  simp only [Bool.or_eq_true]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact .inl (.inl (.inl test))
  · exact .inl (.inl (.inr test))
  · exact .inl (.inr test)
  · exact .inr test

theorem lo_match {c : Cell} {r : Row} {g : Site → Site} {masks : Array Nat} (tw : Twists r)
    (ok : slotsOk c = true) (hm : maskOk masks r = true) :
    related masks (recKey c (r.get ∘ g)).lo (recKey c g).lo = true ∧
    related masks (recKey c g).lo (recKey c (r.get ∘ g)).lo = true := by
  simp only [maskOk, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, List.mem_finRange,
    true_implies] at hm
  have look (j : Fin 8) : ∃ (p : Label) (a : Fin 4),
      field (recKey c (r.get ∘ g)).lo j.val.toUInt64 = lowField (posIdx r p).val (a.val ^^^ twist r p) ∧
      field (recKey c g).lo j.val.toUInt64 = lowField p.val a.val := by
    obtain ⟨-, h, low, slot, only⟩ := slotsOk_spec ok j
    refine ⟨spot g h, ⟨axis0 g h, Nat.mod_lt _ (by decide)⟩, ?_, lo_field ok g j low slot only⟩
    rw [lo_field ok _ j low slot only, spot_left tw, axis0_left tw]
  obtain ⟨⟨w, hw, b, -, hb⟩, ⟨w', hw', b', -, hb'⟩⟩ := hm
  constructor
  · refine related_of_bit hw (n := b) fun j => ?_
    obtain ⟨p, a, e1, e2⟩ := look j
    rw [e1, e2]
    exact hb p a
  · refine related_of_bit hw' (n := b') fun j => ?_
    obtain ⟨p, a, e1, e2⟩ := look j
    rw [e1, e2]
    exact hb' p a

private theorem color_bit : ∀ i : Fin 64, color.toBitVec[i.val] = decide (i.val = 49) := by
  decide +kernel

private theorem color_split : ∀ x y : UInt64, x ^^^ y = color →
    (x &&& color = 0 ∧ y &&& color ≠ 0) ∨ (y &&& color = 0 ∧ x &&& color ≠ 0) := by
  intro x y h
  have key (z : UInt64) : z &&& color = if z.toBitVec[49] then color else 0 := by
    apply UInt64.toBitVec_inj.mp
    ext i hi
    have bit : color.toBitVec[i] = decide (i = 49) := color_bit ⟨i, hi⟩
    rw [UInt64.toBitVec_and, BitVec.getElem_and, bit]
    by_cases e : i = 49
    · subst e
      cases z.toBitVec[49] <;> simp [bit]
    · cases z.toBitVec[49] <;> simp [bit, e]
  have flips : (x.toBitVec[49] ^^ y.toBitVec[49]) = true := by
    have e := congrArg (fun z : UInt64 => z.toBitVec[49]) h
    simp only [UInt64.toBitVec_xor, BitVec.getElem_xor] at e
    exact e.trans (color_bit 49)
  have ne : color ≠ 0 := by decide
  rw [key, key]
  revert flips
  cases x.toBitVec[49] <;> cases y.toBitVec[49] <;> simp [ne]

/-- A cell that passes contains no pair of records related by the image. -/
theorem no_match {shift : UInt64} {bins : Bins} {masks : Array Nat} {inv : ByteArray}
    (hinv : invOk masks inv = true) {size : Array Nat → Nat}
    (pass : bins.all (fun b => binPass masks inv b (size b)) = true)
    {c : Cell} {r : Row} {g : Site → Site} (tw : Twists r) (ok : slotsOk c = true)
    (hm : maskOk masks r = true) (hg : InCell c g)
    (rigid : ∀ h : Label, (g ⟨4 * h.val + 1, by omega⟩).val / 4 = (spot g h).val)
    (hx : Holds shift bins (recKey c (r.get ∘ g))) (hy : Holds shift bins (recKey c g)) : False := by
  have hi := hi_match tw hg rigid
  obtain ⟨r1, r2⟩ := lo_match (g := g) tw ok hm
  rcases color_split _ _ hi with ⟨z, o⟩ | ⟨z, o⟩
  · rw [bins_clear hinv pass hx hy z o hi] at r1
    exact Bool.noConfusion r1
  · rw [bins_clear hinv pass hy hx z o ((UInt64.xor_comm ..).trans hi)] at r2
    exact Bool.noConfusion r2

/-! ### The table of key contributions -/

theorem toUSize_add (a b : Nat) : (a+b).toUSize = a.toUSize + b.toUSize := USize.ofNat_add a b
theorem toUSize_mul (a b : Nat) : (a*b).toUSize = a.toUSize * b.toUSize := USize.ofNat_mul a b
theorem toUSize_toNat (x : USize) : x.toNat.toUSize = x := USize.ofNat_toNat

theorem put_eq {a : Array Nat} {i : Nat} (h : i < a.size) (hs : a.size < 4294967295) (v : UInt64) :
    put a i.toUSize v = a.set i v.toNat h := by
  have lt : i.toUSize < a.size.toUSize := by
    rw [USize.lt_iff_toNat_lt, usz (by omega), usz (by omega)]
    exact h
  unfold put
  rw [dite_eq_left lt]
  simp only [Array.uset, usz (show i < 4294967296 by omega)]

theorem word_put {a : Array Nat} (hs : a.size = 8192) {i j : Nat} (hi : i < 8192) (hj : j < 8192)
    (v : UInt64) : (put a i.toUSize v).size = 8192 ∧
      word (put a i.toUSize v) j.toUSize = if i = j then v else word a j.toUSize := by
  rw [put_eq (by omega) (by omega)]
  refine ⟨by simp [hs], ?_⟩
  rw [word_get (by simp [hs, hj]) (by simp [hs]), word_get (by omega) (by omega),
    Array.getElem_set]
  split
  · exact toUInt64_toNat v
  · rfl

theorem byte_row (r : Row) {z : USize} (s : Site) (h : z.toNat = s.val) :
    (byte (rowBytes r) z).toNat = (r.get s).val := by
  have size : (rowBytes r).size = 64 := by simp [rowBytes, ByteArray.size]
  have lt : z < (rowBytes r).size.toUSize := by
    rw [USize.lt_iff_toNat_lt, size, usz (by omega), h]
    exact s.isLt
  unfold byte
  rw [dite_eq_left lt]
  have b := (r.get s).isLt
  simp only [ByteArray.uget, rowBytes, UInt8.toNat_toUSize]
  have e : (r.toArray.map fun s => s.val.toUInt8)[z.toNat]'(by simp [h]) = (r.get s).val.toUInt8 := by
    simp only [Array.getElem_map, h]
    rfl
  refine (congrArg UInt8.toNat e).trans ?_
  rw [Nat.toUInt8, UInt8.toNat_ofNat']
  omega

/-- The byte tables compute with rotation rows. -/
structure Turns (t : Tables) : Prop where
  turn : ∀ u < 192, ∀ s : Site,
    (byte t.turns (256 * s.val + u).toUSize).toNat = ((rotAt t u).get s).val
  quotient : ∀ i < 192, ∀ j < 192, (byte t.quotient (256*i + j).toUSize).toNat < 192 ∧
    ∀ s, (rotAt t i).get ((rotAt t (byte t.quotient (256*i + j).toUSize).toNat).get s) =
      (rotAt t j).get s

theorem turns_spec {t : Tables} (h : turnsOk t = true) (h' : quotientOk t = true) : Turns t := by
  simp only [turnsOk, List.all_eq_true, List.mem_range, List.mem_finRange, true_implies,
    beq_iff_eq] at h
  simp only [quotientOk, List.all_eq_true, List.mem_range, List.mem_finRange, true_implies,
    beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h'
  exact ⟨h, h'⟩

/-- The label whose image under the tail is the image of b under the frame. -/
def supply (f tail : FrameRow) (b : Label) : Label :=
  ⟨(tail.bwd.get (f.fwd.get ⟨4 * b.val, by omega⟩)).val / 4, by omega⟩

/-- A site of the record, if its parent were the rotation u. -/
def through (f tail : FrameRow) (u : Row) (s : Site) : Site :=
  f.fwd.get (u.get (f.bwd.get (tail.fwd.get s)))

def entry (P : Label → Label → Nat → Nat → Key) (t : Tables) (f tail : FrameRow) (b : Label) (u : Nat) : Key :=
  let h := supply f tail b
  let g := through f tail (rotAt t u)
  P h (spot g h) (axis0 g h) (axis1 g h)

/-- Two arrays hold the contributions of every label. -/
def Parts (his los : Array Nat) (P : Label → Label → Nat → Nat → Key) : Prop :=
  ∀ (h p : Label) (a b : Nat), a < 4 → b < 4 → ∀ e : USize,
    e.toNat = 256 * h.val + 16 * p.val + 4 * a + b →
      word his e = (P h p a b).hi ∧ word los e = (P h p a b).lo

theorem partTable_parts (c : Cell) : Parts (partTable c).1 (partTable c).2 (part c) := by
  intro h p a b ha hb e he
  have lt : 256 * h.val + 16 * p.val + 4 * a + b < 4096 := by omega
  have arg : part c ⟨(256 * h.val + 16 * p.val + 4 * a + b)/256, by omega⟩
      ⟨(256 * h.val + 16 * p.val + 4 * a + b)%256/16, by omega⟩
      ((256 * h.val + 16 * p.val + 4 * a + b)%16/4) ((256 * h.val + 16 * p.val + 4 * a + b)%4) =
      part c h p a b := by
    congr 1
    · apply Fin.ext; simp only; omega
    · apply Fin.ext; simp only; omega
    · omega
    · omega
  rw [← toUSize_toNat e, he]
  constructor
  · rw [word_get (by simpa [partTable] using lt) (by simp [partTable])]
    simp only [partTable, Array.getElem_map, Array.getElem_ofFn, arg, toUInt64_toNat]
  · rw [word_get (by simpa [partTable] using lt) (by simp [partTable])]
    simp only [partTable, Array.getElem_map, Array.getElem_ofFn, arg, toUInt64_toNat]

private theorem siteOf_lt (r : Row) {i : Nat} (h : i < 64) : siteOf r i = (r.get ⟨i, h⟩).val :=
  dite_eq_left h

/-- The table holds the contribution of every label and rotation. -/
def Filled (tab : Array Nat) (v : Nat → Nat → Key) (done : Nat → Nat → Prop) : Prop :=
  tab.size = 8192 ∧ ∀ b < 16, ∀ u < 192, done b u →
    word tab (512*b + 2*u).toUSize = (v b u).hi ∧ word tab (512*b + 2*u + 1).toUSize = (v b u).lo

theorem routeTable_spec {t : Tables} (ht : Turns t) {P : Label → Label → Nat → Nat → Key}
    {his los : Array Nat} (parts : Parts his los P) (f tail : FrameRow)
    {tab : Array Nat} (hs : tab.size = 8192) :
    Filled (routeTable t his los f tail (rowBytes f.fwd) tab)
      (fun b u => if h : b < 16 then entry P t f tail ⟨b, h⟩ u else default) (fun _ _ => True) := by
  unfold routeTable
  refine iter_zero (fun b tab => Filled tab
    (fun b u => if h : b < 16 then entry P t f tail ⟨b, h⟩ u else default) (fun b' _ => b' < b))
    (fun tab => Filled tab _ _) ⟨hs, fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩ ?_
    fun tab inv => ⟨inv.1, fun b hb u hu _ => inv.2 b hb u hu hb⟩
  intro b tab hb inv
  dsimp only
  refine iter_zero (fun n tab => Filled tab
    (fun b u => if h : b < 16 then entry P t f tail ⟨b, h⟩ u else default)
    (fun b' u => b' < b ∨ b' = b ∧ u < n)) (fun tab => Filled tab _ _)
    ⟨inv.1, fun b' h1 u h2 h => inv.2 b' h1 u h2 (h.resolve_right fun h => Nat.not_lt_zero _ h.2)⟩ ?_
    fun tab inv => ⟨inv.1, fun b' h1 u h2 h => inv.2 b' h1 u h2 (by omega)⟩
  intro u tab hu inv
  obtain ⟨h, hh⟩ : ∃ h, h = supply f tail ⟨b, hb⟩ := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = through f tail (rotAt t u) := ⟨_, rfl⟩
  have label : siteOf tail.bwd (siteOf f.fwd (4*b)) / 4 = h.val := by
    rw [siteOf_lt f.fwd (by omega), siteOf_lt _ (Fin.isLt _), hh]
    rfl
  have read (i : Nat) (hi : 4 * h.val + i < 64) :
      (byte (rowBytes f.fwd) (byte t.turns ((siteOf f.bwd (siteOf tail.fwd (4*h.val+i)) * 256).toUSize +
        u.toUSize))).toNat = (g ⟨4 * h.val + i, hi⟩).val := by
    rw [siteOf_lt tail.fwd hi, siteOf_lt _ (Fin.isLt _), ← toUSize_add, Nat.mul_comm, hg]
    exact byte_row _ _ (ht.turn u hu _)
  have hx : (byte (rowBytes f.fwd) (byte t.turns
      ((siteOf f.bwd (siteOf tail.fwd (4*h.val)) * 256).toUSize + u.toUSize))).toNat =
      (g ⟨4 * h.val, by omega⟩).val := read 0 (by omega)
  have hy := read 1 (by omega)
  rw [label]
  suffices step : ∀ x y : USize, x.toNat = (g ⟨4 * h.val, by omega⟩).val →
      y.toNat = (g ⟨4 * h.val + 1, by omega⟩).val →
      Filled (put (put tab ((512*b).toUSize + 2*u.toUSize)
          (word his ((256*h.val).toUSize + 4*x + (y &&& (3 : USize)))))
        ((512*b).toUSize + 2*u.toUSize + 1)
          (word los ((256*h.val).toUSize + 4*x + (y &&& (3 : USize)))))
        (fun b u => if h : b < 16 then entry P t f tail ⟨b, h⟩ u else default)
        (fun b' u' => b' < b ∨ b' = b ∧ u' < u + 1) from step _ _ hx hy
  clear hx hy read label
  intro x y hx hy
  have index : ((256*h.val).toUSize + 4*x + (y &&& (3 : USize))).toNat =
      256 * h.val + 16 * (spot g h).val + 4 * axis0 g h + axis1 g h := by
    have x64 : x.toNat < 64 := by rw [hx]; exact Fin.isLt _
    have e : (256*h.val).toUSize + 4*x + (y &&& (3 : USize)) =
        (256*h.val + 4*x.toNat + y.toNat % 4).toUSize := by
      rw [toUSize_add, toUSize_add, toUSize_mul 4, toUSize_toNat]
      congr 1
      apply USize.toNat_inj.mp
      rw [USize.toNat_and, usz (by omega), show (3 : USize).toNat = 2^2 - 1 by
        exact usz (r := 3) (by decide), Nat.and_two_pow_sub_one_eq_mod]
    rw [e, usz (by omega)]
    simp only [spot, axis0, axis1, hx, hy]
    omega
  obtain ⟨e1, e2⟩ := parts h (spot g h) (axis0 g h) (axis1 g h)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) _ index
  rw [e1, e2]
  have i1 : (512*b).toUSize + 2*u.toUSize = (512*b + 2*u).toUSize := by
    rw [toUSize_add, toUSize_mul 2]; rfl
  have i2 : (512*b).toUSize + 2*u.toUSize + 1 = (512*b + 2*u + 1).toUSize := by
    rw [i1, toUSize_add _ 1]; rfl
  rw [i2, i1]
  have p1 {j : Nat} (hj : j < 8192) := word_put inv.1 (i := 512*b+2*u) (by omega) hj
    (P h (spot g h) (axis0 g h) (axis1 g h)).hi
  have p2 {j : Nat} (hj : j < 8192) := word_put (p1 (j := 0) (by omega)).1
    (i := 512*b+2*u+1) (by omega) hj (P h (spot g h) (axis0 g h) (axis1 g h)).lo
  refine ⟨(p2 (j := 0) (by omega)).1, fun b' hb' u' hu' done => ?_⟩
  rw [(p2 (by omega)).2, (p2 (by omega)).2, (p1 (by omega)).2, (p1 (by omega)).2]
  by_cases same : b' = b ∧ u' = u
  · obtain ⟨rfl, rfl⟩ := same
    rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left rfl]
    simp only [hb, entry, hh, hg]
    exact ⟨rfl, rfl⟩
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    exact inv.2 b' hb' u' hu' (by omega)

def codeAt (data : ByteArray) (p : Nat) (b : Nat) : Nat := (byte data (p + b).toUSize).toNat

/-- The table entry read for label b of the state at p, relative to label j. -/
theorem entry_index (t : Tables) (data : ByteArray) (p : Nat) (j b : Label) :
    512*b.val.toUSize + 2 * byte t.quotient (byte data (p.toUSize + j.val.toUSize) * 256 +
      byte data (p.toUSize + b.val.toUSize)) =
    (512 * b.val + 2 * (byte t.quotient
      (256 * codeAt data p j.val + codeAt data p b.val).toUSize).toNat).toUSize := by
  have e : byte data (p.toUSize + j.val.toUSize) * 256 + byte data (p.toUSize + b.val.toUSize) =
      (256 * codeAt data p j.val + codeAt data p b.val).toUSize := by
    rw [toUSize_add, toUSize_mul, codeAt, codeAt, toUSize_toNat, toUSize_toNat, toUSize_add,
      toUSize_add, USize.mul_comm]
    rfl
  rw [e, toUSize_add (512 * b.val), toUSize_mul 512, toUSize_mul 2, toUSize_toNat]
  rfl

theorem keyAt_spec {t : Tables} (ht : Turns t) {tab : Array Nat} {v : Nat → Nat → Key}
    (filled : Filled tab v fun _ _ => True) (data : ByteArray) (p : Nat) (j : Label)
    (codes : ∀ b < 16, codeAt data p b < 192) :
    let q (b : Label) := (byte t.quotient (256 * codeAt data p j.val + codeAt data p b.val).toUSize).toNat
    keyAt data t.quotient tab j.val.toUSize p.toUSize =
      ⟨xsum fun b => (v b.val (q b)).hi, xsum fun b => (v b.val (q b)).lo⟩ := by
  intro q
  have at_ (b : Label) {i : USize} (hi : i = b.val.toUSize) :
      512*i + 2 * byte t.quotient (byte data (p.toUSize + j.val.toUSize) * 256 +
        byte data (p.toUSize + i)) = (512 * b.val + 2 * q b).toUSize := by
    subst hi
    exact entry_index t data p j b
  have get (b : Label) := filled.2 b.val b.isLt (q b)
    (ht.quotient _ (codes _ j.isLt) _ (codes _ b.isLt)).1 trivial
  have succ (n : Nat) : n.toUSize + 1 = (n+1).toUSize := (toUSize_add n 1).symm
  simp only [keyAt, at_ 0 (i := 0) rfl, at_ 1 (i := 1) rfl, at_ 2 (i := 2) rfl, at_ 3 (i := 3) rfl, at_ 4 (i := 4) rfl, at_ 5 (i := 5) rfl, at_ 6 (i := 6) rfl,
    at_ 7 (i := 7) rfl, at_ 8 (i := 8) rfl, at_ 9 (i := 9) rfl, at_ 10 (i := 10) rfl, at_ 11 (i := 11) rfl, at_ 12 (i := 12) rfl, at_ 13 (i := 13) rfl, at_ 14 (i := 14) rfl,
    at_ 15 (i := 15) rfl]
  simp only [succ, (get _).1, (get _).2, xsum_eq]

/-! ### Emission never loses a record -/

/-- If the later bins are intact then so were the earlier ones, and every
record is kept. -/
def Kept (shift : UInt64) (a b : Bins) : Prop :=
  b ≠ #[] → a ≠ #[] ∧ (Whole a → Whole b ∧ ∀ k, Holds shift a k → Holds shift b k)

theorem Kept.refl {shift : UInt64} (a : Bins) : Kept shift a a := fun h => ⟨h, fun w => ⟨w, fun _ => id⟩⟩

theorem Kept.trans {shift : UInt64} {a b c : Bins} (h : Kept shift a b) (h' : Kept shift b c) :
    Kept shift a c := fun hc => by
  obtain ⟨hb, f⟩ := h' hc
  obtain ⟨ha, g⟩ := h hb
  exact ⟨ha, fun w => ⟨(f (g w).1).1, fun k hk => (f (g w).1).2 k ((g w).2 k hk)⟩⟩

theorem emit_kept (shift : UInt64) (bins : Bins) (k : Key) : Kept shift bins (emit shift bins k) := by
  intro h
  constructor
  · rintro rfl
    apply h
    unfold emit
    dsimp only
    split
    · rename_i h
      exact absurd (usize_lt h) (Nat.not_lt_zero _)
    · rfl
  · intro w
    obtain ⟨-, w', -, keep⟩ := (emit_spec shift bins k w).resolve_left h
    exact ⟨w', keep⟩

/-- Every step of a loop is performed, with a history and a future. -/
theorem iter_visit {α : Type} {R : α → α → Prop} (refl : ∀ a, R a a)
    (trans : ∀ {a b c}, R a b → R b c → R a c) {f : Nat → α → α} (step : ∀ j a, R a (f j a)) :
    ∀ (n i : Nat) (a : α), R a (iter f n i a) ∧
      ∀ j, i ≤ j → j < i + n → ∃ b, R a b ∧ R (f j b) (iter f n i a)
  | 0, _, a => ⟨refl a, fun j h1 h2 => by omega⟩
  | n+1, i, a => by
    obtain ⟨h, v⟩ := iter_visit refl trans step n (i+1) (f i a)
    refine ⟨trans (step i a) h, fun j h1 h2 => ?_⟩
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact ⟨a, refl a, h⟩
    · obtain ⟨b, h3, h4⟩ := v j h1 (by omega)
      exact ⟨b, trans (step i a) h3, h4⟩

theorem foldl_visit {α β : Type} {R : α → α → Prop} (refl : ∀ a, R a a)
    (trans : ∀ {a b c}, R a b → R b c → R a c) {f : α → β → α} (step : ∀ a x, R a (f a x)) :
    ∀ (l : List β) (a : α), R a (l.foldl f a) ∧
      ∀ x ∈ l, ∃ b, R a b ∧ R (f b x) (l.foldl f a)
  | [], a => ⟨refl a, fun _ h => absurd h List.not_mem_nil⟩
  | y :: l, a => by
    obtain ⟨h, v⟩ := foldl_visit refl trans step l (f a y)
    refine ⟨trans (step a y) h, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨a, refl a, h⟩
    · obtain ⟨b, h3, h4⟩ := v x hx
      exact ⟨b, trans (step a y) h3, h4⟩

theorem emitGroup_spec (t : Tables) (fr : Frontier) (shift : UInt64) (tab : Array Nat) (j : USize)
    (e : Nat) (bins : Bins) : Kept shift bins (emitGroup t fr shift tab j e bins) ∧
      (emitGroup t fr shift tab j e bins ≠ #[] → Whole bins → ∀ i < fr.count.getD e 0,
        Holds shift (emitGroup t fr shift tab j e bins)
          (keyAt fr.data t.quotient tab j (fr.start.getD e 0 + 16 * i).toUSize)) := by
  obtain ⟨h, v⟩ := iter_visit (R := Kept shift) Kept.refl Kept.trans
    (f := fun i bins => emit shift bins (keyAt fr.data t.quotient tab j
      ((fr.start.getD e 0).toUSize + 16 * i.toUSize)))
    (fun _ _ => emit_kept _ _ _) (fr.count.getD e 0) 0 bins
  refine ⟨h, fun ne whole i hi => ?_⟩
  obtain ⟨b, h1, h2⟩ := v i (Nat.zero_le _) (by omega)
  have ne' := (h2 ne).1
  have wb := ((h1 (emit_kept _ _ _ ne').1).2 whole).1
  obtain ⟨-, w', holds, -⟩ := (emit_spec _ _ _ wb).resolve_left ne'
  have := ((h2 ne).2 w').2 _ holds
  rw [toUSize_add, toUSize_mul]
  exact this

/-- The same for the whole state of the generator. -/
def Follows (shift : UInt64) (a b : Progress) : Prop :=
  b.ok = true ∧ b.bins ≠ #[] → (a.ok = true ∧ a.bins ≠ #[]) ∧
    (Whole a.bins ∧ a.tab.size = 8192 → (Whole b.bins ∧ b.tab.size = 8192) ∧
      ∀ k, Holds shift a.bins k → Holds shift b.bins k)

theorem Follows.refl {shift : UInt64} (a : Progress) : Follows shift a a :=
  fun h => ⟨h, fun w => ⟨w, fun _ => id⟩⟩

theorem Follows.trans {shift : UInt64} {a b c : Progress} (h : Follows shift a b)
    (h' : Follows shift b c) : Follows shift a c := fun hc => by
  obtain ⟨hb, f⟩ := h' hc
  obtain ⟨ha, g⟩ := h hb
  exact ⟨ha, fun w => ⟨(f (g w).1).1, fun k hk => (f (g w).1).2 k ((g w).2 k hk)⟩⟩

theorem Follows.fail {shift : UInt64} {a b : Progress} (h : b.ok = false) : Follows shift a b :=
  fun hb => by rw [h] at hb; exact Bool.noConfusion hb.1

/-! ### Records of states -/

/-- A state as a map of site numbers. -/
def sites (x : State) (s : Site) : Site := siteToIndex (x.val (siteFromIndex s))

private theorem index_site (s : StickerSite) : siteFromIndex (siteToIndex s) = s :=
  siteIndexEquiv.apply_symm_apply s

private theorem site_index (s : Site) : siteToIndex (siteFromIndex s) = s :=
  siteIndexEquiv.symm_apply_apply s

private theorem get_of {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by simp [Vector.get]; rfl

private theorem corner_index (c : Corner) : cornerFromIndex (cornerToIndex c) = c :=
  cornerIndexEquiv.apply_symm_apply c

private theorem index_corner (b : Label) : cornerToIndex (cornerFromIndex b) = b :=
  cornerIndexEquiv.symm_apply_apply b

theorem rep_sites {r : Row} {x : State} (h : Represents r x) : r.get = sites x := by
  funext s
  rw [sites, h s, site_index]

theorem sites_rep (x : State) : Represents (Vector.ofFn (sites x)) x := by
  intro i
  rw [get_of, sites, index_site]

private theorem site_at : ∀ (b : Label) (a : Fin 4),
    siteFromIndex ⟨4 * b.val + a.val, by omega⟩ = (cornerFromIndex b, a) := by decide

private theorem index_at (c : Corner) (a : Axis) :
    (siteToIndex (c, a)).val = 4 * (cornerToIndex c).val + a.val := rfl

theorem spot_idx (x : State) (h : Label) : posIdx (Vector.ofFn (sites x)) h = spot (sites x) h := by
  apply Fin.ext
  simp only [spot, posIdx, get_of]

theorem spot_sites (x : State) (h : Label) :
    cornerFromIndex (spot (sites x) h) = pos x (cornerFromIndex h) :=
  (congrArg cornerFromIndex (spot_idx x h)).symm.trans (pos_rep (sites_rep x) h).symm

def cellAt (x : State) : Cell := ⟨colors (pattern x), partners (pattern x)⟩

theorem sites_inCell (x : State) : InCell (cellAt x) (sites x) where
  color h := by
    have e := colors_rep (sites_rep x)
    simp only [cellAt, ← e, colorsRow, get_of, spot_idx]
  mate h := by
    apply cornerIndexEquiv.injective
    change cornerFromIndex _ = cornerFromIndex _
    rw [spot_sites, cellAt]
    simp only [partners, get_of, corner_index, mate_spec]
    have o : ∀ i : Label, opposite (cornerFromIndex i) = cornerFromIndex (opp i) := by decide
    rw [← o, spot_sites]
  bij := by
    refine Finite.injective_iff_bijective.mp fun a b e => ?_
    have := congrArg cornerFromIndex e
    rw [spot_sites, spot_sites] at this
    exact cornerIndexEquiv.injective (pos_inj x this)

theorem sites_rigid (x : State) (h : Label) :
    (sites x ⟨4 * h.val + 1, by omega⟩).val / 4 = (spot (sites x) h).val := by
  have e (a : Fin 4) : (sites x ⟨4 * h.val + a.val, by omega⟩).val / 4 =
      (cornerToIndex (pos x (cornerFromIndex h))).val := by
    rw [sites, site_at, ← pos_axis x _ a]
    have := (x.val (cornerFromIndex h, a)).2.isLt
    simp only [siteToIndex]
    omega
  have e0 : (spot (sites x) h).val = (cornerToIndex (pos x (cornerFromIndex h))).val := by
    rw [← spot_sites, index_corner]
  rw [e0]
  exact e 1

private theorem eq_cell {c d : Cell} (h : ∀ i, c.colors.get i = d.colors.get i)
    (h' : ∀ i, c.partners.get i = d.partners.get i) : c = d := by
  have a : c.colors = d.colors := by
    apply Vector.ext
    intro i hi
    exact h ⟨i, hi⟩
  have b : c.partners = d.partners := by
    apply Vector.ext
    intro i hi
    exact h' ⟨i, hi⟩
  cases c
  cases d
  simp only at a b
  rw [a, b]

theorem shift_image (f : Frame) (x : State) : shift (action f) (cellAt x) = cellAt (image f x) := by
  simp only [shift, cellAt, shift_color, shift_mate, pattern_image]

theorem shift_comp (f g : Frame) (c : Cell) :
    shift (action f) (shift (action g) c) = shift (action (f*g)) c := by
  have e (q : Corner) : (f*g).cornerPerm q = f.cornerPerm (g.cornerPerm q) :=
    congrArg (fun e : Equiv.Perm Corner => e q) (Frame.cornerHom.map_mul f g)
  have e' (q : Corner) : (f*g).cornerPerm.symm q = g.cornerPerm.symm (f.cornerPerm.symm q) := by
    rw [Equiv.symm_apply_eq, e, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply eq_cell <;> intro i <;>
    simp only [shift, shiftColor, shiftMate, action, get_of, corner_index, e, e']
  generalize c.colors.get _ = a
  generalize c.colors.get _ = b
  generalize c.colors.get _ = d
  cases a <;> cases b <;> cases d <;> rfl

theorem shift_one {c : Cell} (h : c.colors.get 15 = false) : shift (action 1) c = c := by
  have e (q : Corner) : (1 : Frame).cornerPerm q = q :=
    congrArg (fun e : Equiv.Perm Corner => e q) Frame.cornerHom.map_one
  have e' (q : Corner) : (1 : Frame).cornerPerm.symm q = q := by rw [Equiv.symm_apply_eq, e]
  apply eq_cell <;> intro i <;>
    simp only [shift, shiftColor, shiftMate, action, get_of, index_corner, e, e', h, Bool.xor_false]

/-- The tail acts on cells like a frame, though it is no frame. -/
theorem shift_tail {tail : FrameRow} {y : State} (hy : Represents tail.fwd y)
    (inv : ∀ s, tail.bwd.get (tail.fwd.get s) = s) (x : State) :
    shift (rowAction tail) (cellAt (x*y)) = cellAt x := by
  have back : Represents tail.bwd y⁻¹ := by
    intro s
    have e : tail.fwd.get (sites y⁻¹ s) = s := by
      rw [rep_sites hy, sites, sites, index_site]
      change siteToIndex ((y.val * y.val⁻¹) _) = s
      rw [mul_inv_cancel]
      exact site_index s
    have := inv (sites y⁻¹ s)
    rw [e] at this
    rw [this, sites, index_site]
  have f1 (i : Label) : posIdx tail.fwd i = cornerToIndex (pos y (cornerFromIndex i)) := by
    rw [pos_rep hy, index_corner]
  have f2 (i : Label) : posIdx tail.bwd i = cornerToIndex (pos y⁻¹ (cornerFromIndex i)) := by
    rw [pos_rep back, index_corner]
  apply eq_cell <;> intro i
  · simp only [shift, shiftColor, rowAction, cellAt, colors, get_of, f2, corner_index, pattern,
      pos_mul, inv_pos, reference_index_fifteen]
    have xor3 : ∀ a b c : Bool, ((a ^^ b) ^^ (c ^^ b)) = (a ^^ c) := by decide
    have split (u v w : ℤˣ) : decide (u ≠ w) = (decide (u ≠ v) ^^ decide (w ≠ v)) := by
      rcases Int.units_eq_one_or u with rfl | rfl <;>
        rcases Int.units_eq_one_or v with rfl | rfl <;>
        rcases Int.units_eq_one_or w with rfl | rfl <;> decide
    exact (split _ _ _).symm
  · simp only [shift, shiftMate, rowAction, cellAt, partners, get_of, f1, f2, corner_index]
    congr 1
    apply pos_inj x
    rw [← pos_mul, mate_spec, mate_spec, pos_mul, inv_pos]

/-- The sixteen bytes from p on name the rotation of every piece of x. -/
def Decodes (t : Tables) (data : ByteArray) (p : Nat) (x : State) : Prop :=
  ∀ (b : Label) (a : Fin 4), x.val (cornerFromIndex b, a) =
    siteFromIndex ((rotAt t (codeAt data p b.val)).get ⟨4 * b.val + a.val, by omega⟩)

/-- Every rotation row is the row of a frame. -/
def Rigid (t : Tables) : Prop := ∀ u < 192, ∃ R : Frame, rotAt t u = (frameRow R).fwd

private theorem frame_fwd (f : Frame) (s : Site) :
    siteFromIndex ((frameRow f).fwd.get s) = f.sitePerm (siteFromIndex s) := by
  simp only [frameRow, get_of, index_site]

private theorem frame_bwd (f : Frame) (s : Site) :
    siteFromIndex ((frameRow f).bwd.get s) = f.sitePerm⁻¹ (siteFromIndex s) := by
  simp only [frameRow, get_of, index_site]

/-- The home label of the piece that a frame moves to the reference. -/
def lead (f : Frame) : Label := cornerToIndex (f.cornerPerm.symm referenceCorner)

theorem lead_site (f : Frame) : siteOf (frameRow f).bwd 60 / 4 = (lead f).val := by
  rw [siteOf_lt _ (by decide)]
  simp only [frameRow, get_of]
  have e : siteFromIndex ⟨60, by decide⟩ = (referenceCorner, 0) := by decide
  rw [e]
  change (siteToIndex (f.cornerPerm.symm referenceCorner, f.axes.symm 0)).val / 4 = _
  rw [index_at]
  have := (f.axes.symm 0).isLt
  simp only [lead]
  omega

theorem image_pose {t : Tables} {data : ByteArray} {p : Nat} {x : State} (dec : Decodes t data p x)
    (f R : Frame) (hR : rotAt t (codeAt data p (lead f).val) = (frameRow R).fwd) :
    (image f x).val = f.sitePerm * R.sitePerm⁻¹ * x.val * f.sitePerm⁻¹ := by
  have pose : referencePose (reframeState f x) = f * R * f⁻¹ := by
    refine Frame.determined_at _ _ referenceCorner fun a => ?_
    rw [← (referencePose_spec (reframeState f x)).2 a]
    have m1 : (f * R * f⁻¹).sitePerm = f.sitePerm * R.sitePerm * f.sitePerm⁻¹ := by
      change Frame.siteHom (f * R * f⁻¹) = _
      rw [map_mul, map_mul, map_inv]
      rfl
    rw [m1]
    change f.sitePerm (x.val (f.cornerPerm.symm referenceCorner, f.axes.symm a)) =
      f.sitePerm (R.sitePerm (f.cornerPerm.symm referenceCorner, f.axes.symm a))
    have d := dec (lead f) (f.axes.symm a)
    rw [hR, frame_fwd, site_at, lead, corner_index] at d
    rw [d]
  have e : (image f x).val = (referencePose (reframeState f x)).sitePerm⁻¹ *
      (f.sitePerm * x.val * f.sitePerm⁻¹) := rfl
  have m : (f * R * f⁻¹).sitePerm⁻¹ = f.sitePerm * R.sitePerm⁻¹ * f.sitePerm⁻¹ := by
    change (Frame.siteHom (f * R * f⁻¹))⁻¹ = _
    rw [map_mul, map_mul, map_inv]
    change (f.sitePerm * R.sitePerm * f.sitePerm⁻¹)⁻¹ = _
    simp [mul_assoc]
  rw [e, pose, m]
  simp [mul_assoc]

/-- Each label of the parent supplies the contribution of one label of the record. -/
theorem record_term {t : Tables} (ht : Turns t) (hr : Rigid t)
    (P : Label → Label → Nat → Nat → Key)
    {f : Frame} {tail : FrameRow} {y : State} (hy : Represents tail.fwd y)
    (inv : ∀ s, tail.bwd.get (tail.fwd.get s) = s)
    {data : ByteArray} {p : Nat} {x : State} (codes : ∀ b < 16, codeAt data p b < 192)
    (dec : Decodes t data p x) :
    Function.Bijective (supply (frameRow f) tail) ∧
    ∀ b : Label, entry P t (frameRow f) tail b (byte t.quotient
        (256 * codeAt data p (lead f).val + codeAt data p b.val).toUSize).toNat =
      let h := supply (frameRow f) tail b
      P h (spot (sites (image f x * y)) h) (axis0 (sites (image f x * y)) h)
        (axis1 (sites (image f x * y)) h) := by
  obtain ⟨R, hR⟩ := hr _ (codes _ (lead f).isLt)
  have img := image_pose dec f R hR
  let q (b : Label) := (byte t.quotient
    (256 * codeAt data p (lead f).val + codeAt data p b.val).toUSize).toNat
  have same (b : Label) (s : Site)
      (hs : f.cornerPerm.symm (y.val (siteFromIndex s)).1 = cornerFromIndex b) :
      through (frameRow f) tail (rotAt t (q b)) s = sites (image f x * y) s := by
    apply siteIndexEquiv.injective
    change siteFromIndex _ = siteFromIndex _
    rw [through, frame_fwd, sites, index_site]
    change _ = (image f x).val (y.val (siteFromIndex s))
    rw [img]
    let z := (frameRow f).bwd.get (tail.fwd.get s)
    have hz : siteFromIndex z = f.sitePerm⁻¹ (y.val (siteFromIndex s)) := by
      rw [frame_bwd, hy s]
    have quot := (ht.quotient _ (codes _ (lead f).isLt) _ (codes _ b.isLt)).2 z
    have quot := congrArg siteFromIndex quot
    rw [hR, frame_fwd] at quot
    obtain ⟨a, ha⟩ : ∃ a, siteFromIndex z = (cornerFromIndex b, a) :=
      ⟨(siteFromIndex z).2, Prod.ext (by rw [hz]; exact hs) rfl⟩
    have zz : z = ⟨4 * b.val + a.val, by omega⟩ := by
      apply siteIndexEquiv.injective
      change siteFromIndex _ = siteFromIndex _
      rw [ha, site_at]
    have d := dec b a
    rw [← zz, ← ha, ← quot] at d
    have d := congrArg (fun w => f.sitePerm (R.sitePerm⁻¹ w)) d
    have undo (w : StickerSite) : R.sitePerm⁻¹ (R.sitePerm w) = w := R.sitePerm.symm_apply_apply w
    simp only [undo] at d
    change f.sitePerm (siteFromIndex ((rotAt t (q b)).get z)) = _
    rw [← d, hz]
    rfl
  have label (b : Label) : pos y (cornerFromIndex (supply (frameRow f) tail b)) =
      f.cornerPerm (cornerFromIndex b) := by
    have e : siteFromIndex (tail.fwd.get (tail.bwd.get ((frameRow f).fwd.get ⟨4 * b.val, by omega⟩))) =
        f.sitePerm (cornerFromIndex b, 0) := by
      have surj : Function.Surjective tail.fwd.get := Finite.injective_iff_surjective.mp
        fun s s' e => by rw [← inv s, ← inv s', e]
      obtain ⟨s, hs⟩ := surj ((frameRow f).fwd.get ⟨4 * b.val, by omega⟩)
      rw [← hs, inv, hs, frame_fwd]
      exact congrArg f.sitePerm (site_at b 0)
    rw [← hy] at e
    exact (pos_axis y _ _).symm.trans (congrArg Prod.fst e)
  have bij : Function.Bijective (supply (frameRow f) tail) := by
    refine Finite.injective_iff_bijective.mp fun a b e => ?_
    have := (label a).symm.trans ((congrArg (fun h => pos y (cornerFromIndex h)) e).trans (label b))
    exact cornerIndexEquiv.injective (f.cornerPerm.injective this)
  have term (b : Label) : entry P t (frameRow f) tail b (q b) =
      P (supply (frameRow f) tail b) (spot (sites (image f x * y)) (supply (frameRow f) tail b))
        (axis0 (sites (image f x * y)) (supply (frameRow f) tail b))
        (axis1 (sites (image f x * y)) (supply (frameRow f) tail b)) := by
    have at_ (a : Fin 4) := same b ⟨4 * (supply (frameRow f) tail b).val + a.val, by omega⟩ (by
      rw [site_at, pos_axis, label, Equiv.symm_apply_apply])
    have a0 : through (frameRow f) tail (rotAt t (q b)) ⟨4 * (supply (frameRow f) tail b).val, by omega⟩ =
      sites (image f x * y) ⟨4 * (supply (frameRow f) tail b).val, by omega⟩ := at_ 0
    have a1 : through (frameRow f) tail (rotAt t (q b)) ⟨4 * (supply (frameRow f) tail b).val + 1, by omega⟩ =
      sites (image f x * y) ⟨4 * (supply (frameRow f) tail b).val + 1, by omega⟩ := at_ 1
    simp only [entry, spot, axis0, axis1, a0, a1]
  exact ⟨bij, term⟩

theorem record_sum {t : Tables} (ht : Turns t) (hr : Rigid t) {tab : Array Nat}
    {P : Label → Label → Nat → Nat → Key}
    {f : Frame} {tail : FrameRow} {y : State} (hy : Represents tail.fwd y)
    (inv : ∀ s, tail.bwd.get (tail.fwd.get s) = s)
    (filled : Filled tab (fun b u => if h : b < 16 then entry P t (frameRow f) tail ⟨b, h⟩ u
      else default) fun _ _ => True)
    {data : ByteArray} {p : Nat} {x : State} (codes : ∀ b < 16, codeAt data p b < 192)
    (dec : Decodes t data p x) :
    keyAt data t.quotient tab (siteOf (frameRow f).bwd 60 / 4).toUSize p.toUSize =
      sumKey P (sites (image f x * y)) := by
  rw [lead_site, keyAt_spec ht filled data p (lead f) codes]
  obtain ⟨bij, term⟩ := record_term ht hr P hy inv codes dec
  let q (b : Label) := (byte t.quotient
    (256 * codeAt data p (lead f).val + codeAt data p b.val).toUSize).toNat
  have pick (b : Label) : (if h : b.val < 16 then entry P t (frameRow f) tail ⟨b.val, h⟩ (q b)
      else default) = entry P t (frameRow f) tail b (q b) := dite_eq_left b.isLt
  let e := Equiv.ofBijective _ bij
  simp only [sumKey]
  rw [Key.mk.injEq]
  constructor
  · refine Eq.trans ?_ (xsum_perm e _)
    congr 1
    funext b
    exact congrArg Key.hi ((pick b).trans (term b))
  · refine Eq.trans ?_ (xsum_perm e _)
    congr 1
    funext b
    exact congrArg Key.lo ((pick b).trans (term b))

theorem record_key {t : Tables} (ht : Turns t) (hr : Rigid t) {tab : Array Nat} {c : Cell}
    {f : Frame} {tail : FrameRow} {y : State} (hy : Represents tail.fwd y)
    (inv : ∀ s, tail.bwd.get (tail.fwd.get s) = s)
    (filled : Filled tab (fun b u => if h : b < 16 then entry (part c) t (frameRow f) tail ⟨b, h⟩ u
      else default) fun _ _ => True)
    {data : ByteArray} {p : Nat} {x : State} (codes : ∀ b < 16, codeAt data p b < 192)
    (dec : Decodes t data p x) :
    keyAt data t.quotient tab (siteOf (frameRow f).bwd 60 / 4).toUSize p.toUSize =
      recKey c (sites (image f x * y)) :=
  record_sum ht hr hy inv filled codes dec

/-! ### Cells of the frontier -/

theorem Cell.code_injective : Function.Injective Cell.code := by
  intro c d h
  unfold Cell.code at h
  have lt (m : Partners) : bytes m < 256^16 := by
    simpa only [bytes, List.length_finRange] using digits_lt _ (List.finRange 16)
  have low := congrArg (· % 256^16) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lt _)] at low
  rw [low] at h
  have high : bits c.colors = bits d.colors := Nat.mul_left_cancel (by decide : 0 < 256^16)
    (Nat.add_left_cancel h)
  apply eq_cell <;> intro i
  · have e := digits_inj (List.finRange 16) high i (List.mem_finRange i)
    cases h1 : c.colors.get i <;> cases h2 : d.colors.get i <;> simp_all
  · have e := digits_inj (List.finRange 16) low i (List.mem_finRange i)
    exact Fin.ext (Fin.mk.inj_iff.mp e)

theorem leCell_iff (c d : Cell) : leCell c d = true ↔ c.code ≤ d.code := by
  have lt (m : Partners) : bytes m < 256^16 := by
    simpa only [bytes, List.length_finRange] using digits_lt _ (List.finRange 16)
  have h1 := lt c.partners
  have h2 := lt d.partners
  simp only [leCell, Cell.code, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  generalize 256^16 = K at *
  generalize bytes c.partners = u at *
  generalize bytes d.partners = v at *
  generalize bits c.colors = x
  generalize bits d.colors = y
  constructor
  · rintro (h | ⟨rfl, h⟩)
    · have := Nat.mul_le_mul_left K (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at this
      omega
    · omega
  · intro h
    rcases Nat.lt_trichotomy x y with l | rfl | l
    · exact .inl l
    · exact .inr ⟨rfl, by omega⟩
    · have := Nat.mul_le_mul_left K (Nat.succ_le_of_lt l)
      rw [Nat.mul_succ] at this
      omega

theorem cells_mono {cells : Array Cell} (ok : orderedOk cells = true) :
    ∀ {n e : Nat} {c d : Cell}, cells[e]? = some c → cells[e+n+1]? = some d → c.code < d.code := by
  have next {e : Nat} {c d : Cell} (hc : cells[e]? = some c) (hd : cells[e+1]? = some d) :
      c.code < d.code := by
    have h := List.all_eq_true.mp ok e
      (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hc).1)
    simp only [hc, hd, Bool.not_eq_true'] at h
    have : ¬ d.code ≤ c.code := fun l => by rw [(leCell_iff d c).mpr l] at h; exact Bool.noConfusion h
    omega
  intro n
  induction n with
  | zero => exact next
  | succ n ih =>
    intro e c d hc hd
    have lt := (Array.getElem?_eq_some_iff.mp hd).1
    have hm : cells[e+n+1]? = some (cells[e+n+1]'(by omega)) := Array.getElem?_eq_getElem _
    exact (ih hc hm).trans (next hm hd)

theorem cells_unique {cells : Array Cell} (ok : orderedOk cells = true) {e e' : Nat} {c : Cell}
    (h : cells[e]? = some c) (h' : cells[e']? = some c) : e = e' := by
  rcases Nat.lt_trichotomy e e' with l | l | l
  · obtain ⟨n, rfl⟩ : ∃ n, e' = e+n+1 := ⟨e'-e-1, by omega⟩
    exact absurd (cells_mono ok h h') (Nat.lt_irrefl _)
  · exact l
  · obtain ⟨n, rfl⟩ : ∃ n, e = e'+n+1 := ⟨e-e'-1, by omega⟩
    exact absurd (cells_mono ok h' h) (Nat.lt_irrefl _)

/-- What the run-time check of the tables provides. -/
structure Ready (t : Tables) (words targets : List Row) : Prop where
  frames : t.frames = frameList.toArray
  actions : t.actions = actions.toArray
  tailActions : t.tailActions = t.tails.map rowAction
  turns : Turns t
  rigid : Rigid t
  product : ∀ (k g : Nat) (F G : Frame), t.frames[k]? = some (frameRow F) → t.frames[g]? = some (frameRow G) →
    t.frames[t.product.getD (384*k + g) 0]? = some (frameRow (F*G))
  tails : ∀ r ∈ words, ∃ (i : Nat) (tail : FrameRow), t.tails[i]? = some tail ∧ tail.fwd = r ∧
    ∀ s, tail.bwd.get (tail.fwd.get s) = s
  targets : ∀ r ∈ targets, Twists r ∧ maskOk t.masks r = true
  inv : invOk t.masks t.inv = true

theorem frame_at {t : Tables} (h : t.frames = frameList.toArray) {k : Nat} {r : FrameRow}
    (hk : t.frames[k]? = some r) : ∃ F, r = frameRow F := by
  have m := Array.mem_of_getElem? hk
  rw [h, List.mem_toArray] at m
  obtain ⟨F, -, rfl⟩ := List.mem_map.mp m
  exact ⟨F, rfl⟩

theorem tablesOk_spec {t : Tables} {words targets : List Row}
    (ok : tablesOk t frameList.toArray actions.toArray words targets = true) :
    Ready t words targets := by
  simp only [tablesOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := ok
  refine ⟨h1, h2, h3, turns_spec h4 h5, ?_, ?_, ?_, ?_, h10⟩
  · intro u hu
    have h := List.all_eq_true.mp h7 u (List.mem_range.mpr hu)
    obtain ⟨i, hi, e⟩ := Array.any_eq_true.mp h
    obtain ⟨F, hF⟩ := frame_at h1 (k := i) (by rw [h1]; exact Array.getElem?_eq_getElem hi)
    exact ⟨F, by rw [← hF]; exact (of_decide_eq_true e).symm⟩
  · intro k g F G hk hg
    have h := List.all_eq_true.mp (List.all_eq_true.mp h6 k
      (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hk).1)) g
      (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hg).1)
    rw [hk, hg] at h
    cases hz : t.frames[t.product.getD (384*k + g) 0]? with
    | none => rw [hz] at h; exact Bool.noConfusion h
    | some z =>
      rw [hz] at h
      simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at h
      obtain ⟨H, rfl⟩ := frame_at h1 hz
      have : H = F*G := by
        refine Frame.determined_at _ _ referenceCorner fun a => ?_
        have e := congrArg siteFromIndex (h (siteToIndex (referenceCorner, a)))
        rw [frame_fwd, frame_fwd, frame_fwd, index_site] at e
        rw [e]
        exact (congrArg (fun p : StickerPerm => p (referenceCorner, a))
          (Frame.siteHom.map_mul F G)).symm
      rw [this]
  · intro r hr
    have h := List.all_eq_true.mp h8 r hr
    obtain ⟨i, hi, e⟩ := Array.any_eq_true.mp h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
      true_implies, beq_iff_eq] at e
    exact ⟨i, _, Array.getElem?_eq_getElem hi, e.1, e.2⟩
  · intro r hr
    have h := List.all_eq_true.mp h9 r hr
    rw [Bool.and_eq_true] at h
    exact ⟨twistOk_spec h.1, h.2⟩

/-- The states stored in the frontier. -/
def Parents (t : Tables) (fr : Frontier) : Set State :=
  {x | ∃ e i, i < fr.count.getD e 0 ∧ Decodes t fr.data (fr.start.getD e 0 + 16*i) x}

structure Sound (t : Tables) (fr : Frontier) : Prop where
  blank : ∀ (e : Nat) (c : Cell), fr.cells[e]? = some c → c.colors.get 15 = false
  least : ∀ (e : Nat) (c : Cell), fr.cells[e]? = some c → ∀ F, c.code ≤ (shift (action F) c).code
  ordered : orderedOk fr.cells = true
  group : ∀ e i x, i < fr.count.getD e 0 → Decodes t fr.data (fr.start.getD e 0 + 16*i) x →
    fr.cells[e]? = some (cellAt x) ∧ ∀ b < 16, codeAt fr.data (fr.start.getD e 0 + 16*i) b < 192

theorem frontierOk_spec {t : Tables} {fr : Frontier} {words targets : List Row}
    (ready : Ready t words targets) (ok : frontierOk t fr = true) : Sound t fr := by
  simp only [frontierOk, Bool.and_eq_true] at ok
  obtain ⟨⟨h1, h2⟩, h3⟩ := ok
  have each (e : Nat) (c : Cell) (hc : fr.cells[e]? = some c) : canonicalOk t.actions c = true := by
    have := everyTask_spec h1 e (Array.getElem?_eq_some_iff.mp hc).1
    rwa [hc] at this
  refine ⟨fun e c hc => ?_, fun e c hc F => ?_, h2, fun e i x hi dec => ?_⟩
  · have := each e c hc
    simp only [canonicalOk, Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this.1
  · have := each e c hc
    simp only [canonicalOk, Bool.and_eq_true] at this
    have m : action F ∈ t.actions := by
      rw [ready.actions, List.mem_toArray]
      exact List.mem_map.mpr ⟨F, frame_mem F, rfl⟩
    obtain ⟨j, hj, e⟩ := Array.mem_iff_getElem.mp m
    have := Array.all_eq_true.mp this.2 j hj
    rw [e] at this
    exact (leCell_iff _ _).mp this
  · have lt : e < fr.count.size := by
      by_contra n
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)] at hi
      exact Nat.not_lt_zero _ hi
    have h := everyTask_spec h3 e lt
    rw [Bool.or_eq_true, beq_iff_eq] at h
    have h := h.resolve_left (by omega)
    unfold groupOk at h
    cases hc : fr.cells[e]? with
    | none => rw [hc] at h; exact Bool.noConfusion h
    | some c =>
      rw [hc] at h
      have h := every_spec h i (Nat.zero_le _) (by omega)
      simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
        decide_eq_true_eq, beq_iff_eq] at h
      have codes (b : Nat) (hb : b < 16) : codeAt fr.data (fr.start.getD e 0 + 16*i) b < 192 :=
        (h ⟨b, hb⟩).1.1
      have at_ (b : Label) : (byte t.turns (256 * (4*b.val) +
          (byte fr.data (fr.start.getD e 0 + 16*i + b.val).toUSize).toNat).toUSize).toNat / 4 =
          (spot (sites x) b).val := by
        have turn := ready.turns.turn _ (codes b b.isLt) ⟨4*b.val, by omega⟩
        refine (congrArg (· / 4) turn).trans ?_
        have d : x.val (siteFromIndex ⟨4*b.val, by omega⟩) = _ :=
          (congrArg x.val (site_at b 0)).trans (dec b 0)
        simp only [spot, sites, d, site_index]
        rfl
      simp only [at_] at h
      refine ⟨congrArg some ?_, codes⟩
      apply eq_cell <;> intro b
      · rw [(sites_inCell x).color]
        exact (h b).1.2
      · apply (sites_inCell x).bij.1
        rw [(sites_inCell x).mate]
        exact Fin.ext (h b).2

/-! ### Every record is generated -/

theorem Filled.size {tab : Array Nat} {v : Nat → Nat → Key} {d : Nat → Nat → Prop}
    (h : Filled tab v d) : tab.size = 8192 := h.1

theorem addRoute_follows {t : Tables} {words targets : List Row} (ready : Ready t words targets)
    (fr : Frontier) {fwds : Array ByteArray} (hf : fwds = t.frames.map fun f => rowBytes f.fwd)
    (c : Cell) (shiftBy : UInt64) (tail : FrameRow) (e k : Nat) (st : Progress) (g : Nat) :
    Follows shiftBy st
      (addRoute t fr fwds (partTable c).1 (partTable c).2 shiftBy tail e k st g) := by
  unfold addRoute
  dsimp only
  split
  · rename_i f fwd h1 h2
    obtain rfl : rowBytes f.fwd = fwd := by
      rw [hf, Array.getElem?_map, h1] at h2
      exact Option.some.inj h2
    rcases st with ⟨ok, tab, bins⟩
    dsimp only
    intro good
    have kept := (emitGroup_spec t fr shiftBy (routeTable t (partTable c).1 (partTable c).2 f tail
      (rowBytes f.fwd) tab) (siteOf f.bwd 60 / 4).toUSize e bins).1 good.2
    refine ⟨⟨good.1, kept.1⟩, fun w => ?_⟩
    obtain ⟨w1, w2⟩ := kept.2 w.1
    have size := (routeTable_spec ready.turns (partTable_parts c) f tail w.2).size
    refine ⟨⟨w1, ?_⟩, w2⟩
    rw [size]
  · exact Follows.fail rfl

theorem addRoute_hit {t : Tables} {words targets : List Row} (ready : Ready t words targets)
    {fr : Frontier} {fwds : Array ByteArray} (hf : fwds = t.frames.map fun f => rowBytes f.fwd)
    (c : Cell) (shiftBy : UInt64) {tail : FrameRow} {e k g : Nat} {F : Frame} {x y : State}
    (hF : t.frames[t.product.getD (384*k + g) 0]? = some (frameRow F))
    (hy : Represents tail.fwd y) (inv : ∀ s, tail.bwd.get (tail.fwd.get s) = s)
    {i : Nat} (hi : i < fr.count.getD e 0)
    (codes : ∀ b < 16, codeAt fr.data (fr.start.getD e 0 + 16*i) b < 192)
    (dec : Decodes t fr.data (fr.start.getD e 0 + 16*i) x) {st : Progress}
    (good : (addRoute t fr fwds (partTable c).1 (partTable c).2 shiftBy tail e k st g).bins ≠ #[])
    (w : Whole st.bins ∧ st.tab.size = 8192) :
    Holds shiftBy (addRoute t fr fwds (partTable c).1 (partTable c).2 shiftBy tail e k st g).bins
      (recKey c (sites (image F x * y))) := by
  have hb : fwds[t.product.getD (384*k + g) 0]? = some (rowBytes (frameRow F).fwd) := by
    rw [hf, Array.getElem?_map, hF]
    rfl
  rcases st with ⟨ok, tab, bins⟩
  unfold addRoute at good ⊢
  dsimp only at good w ⊢
  rw [hF, hb] at good ⊢
  dsimp only at good ⊢
  have holds := (emitGroup_spec t fr shiftBy (routeTable t (partTable c).1 (partTable c).2
    (frameRow F) tail (rowBytes (frameRow F).fwd) tab) (siteOf (frameRow F).bwd 60 / 4).toUSize
    e bins).2 good w.1 i hi
  rwa [record_key ready.turns ready.rigid hy inv (routeTable_spec ready.turns (partTable_parts c) _ tail w.2)
    codes dec] at holds

/-- Two frontier cells in one orbit are the same cell. -/
theorem orbit_unique {t : Tables} {fr : Frontier} (sound : Sound t fr) {e e' : Nat} {c c' : Cell}
    (h : fr.cells[e]? = some c) (h' : fr.cells[e']? = some c') {F G : Frame}
    (eq : shift (action F) c = shift (action G) c') : e = e' ∧ shift (action (F⁻¹*G)) c = c := by
  have undo (H K : Frame) (d d' : Cell) (b : d.colors.get 15 = false)
      (eq : shift (action H) d = shift (action K) d') : shift (action (H⁻¹*K)) d' = d := by
    rw [← shift_comp, ← eq, shift_comp, inv_mul_cancel, shift_one b]
  have e1 := undo F G c c' (sound.blank _ _ h) eq
  have e2 := undo G F c' c (sound.blank _ _ h') eq.symm
  have l1 := sound.least _ _ h' (F⁻¹*G)
  have l2 := sound.least _ _ h (G⁻¹*F)
  rw [e1] at l1
  rw [e2] at l2
  obtain rfl := Cell.code_injective (Nat.le_antisymm l1 l2)
  exact ⟨cells_unique sound.ordered h h', e1⟩

theorem action_at {t : Tables} {words targets : List Row} (ready : Ready t words targets) {k : Nat}
    {a : Action} (h : t.actions[k]? = some a) :
    ∃ K, a = action K ∧ t.frames[k]? = some (frameRow K) := by
  rw [ready.actions, List.getElem?_toArray, actions, List.getElem?_map] at h
  obtain ⟨K, hK, rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨K, rfl, ?_⟩
  rw [ready.frames, List.getElem?_toArray, frameList, List.getElem?_map, hK]
  rfl

theorem addTail_follows {t : Tables} {words targets : List Row} (ready : Ready t words targets)
    (fr : Frontier) (locate : Cell → Option (Nat × Nat)) (stabs : Array (List Nat))
    {fwds : Array ByteArray} (hf : fwds = t.frames.map fun f => rowBytes f.fwd)
    (c : Cell) (shiftBy : UInt64) (i : Nat) (st : Progress) :
    Follows shiftBy st
      (addTail t fr locate stabs fwds (partTable c).1 (partTable c).2 shiftBy c i st) := by
  unfold addTail
  dsimp only
  repeat' split
  all_goals first
    | exact Follows.fail rfl
    | exact Follows.refl _
    | exact (foldl_visit Follows.refl Follows.trans
        (addRoute_follows ready fr hf c shiftBy _ _ _) _ _).1

theorem addTail_hit {t : Tables} {words targets : List Row} (ready : Ready t words targets)
    {fr : Frontier} (sound : Sound t fr) (locate : Cell → Option (Nat × Nat))
    {stabs : Array (List Nat)} (hs : stabs = fr.cells.map (stabilizer t))
    {fwds : Array ByteArray} (hf : fwds = t.frames.map fun f => rowBytes f.fwd)
    (shiftBy : UInt64) {n : Nat} {tail : FrameRow} {F : Frame} {x y : State}
    (hx : x ∈ Parents t fr) (ht : t.tails[n]? = some tail)
    (hy : Represents tail.fwd y) (inv : ∀ s, tail.bwd.get (tail.fwd.get s) = s) {st : Progress}
    (good : let c := cellAt (image F x * y)
      let st' := addTail t fr locate stabs fwds (partTable c).1 (partTable c).2 shiftBy c n st
      st'.ok = true ∧ st'.bins ≠ #[])
    (w : Whole st.bins ∧ st.tab.size = 8192) :
    let c := cellAt (image F x * y)
    Holds shiftBy (addTail t fr locate stabs fwds (partTable c).1 (partTable c).2 shiftBy c n st).bins
      (recKey c (sites (image F x * y))) := by
  obtain ⟨e', i, hi, dec⟩ := hx
  obtain ⟨home, codes⟩ := sound.group _ _ _ hi dec
  have ha : t.tailActions[n]? = some (rowAction tail) := by
    rw [ready.tailActions, Array.getElem?_map, ht]
    rfl
  dsimp only at good ⊢
  generalize hc : cellAt (image F x * y) = c at good ⊢
  have hd : shift (rowAction tail) c = shift (action F) (cellAt x) := by
    rw [← hc, shift_tail hy inv, shift_image]
  unfold addTail at good ⊢
  rw [ht, ha] at good ⊢
  dsimp only at good ⊢
  rw [hd] at good ⊢
  cases hl : locate (shift (action F) (cellAt x)) with
  | none => rw [hl] at good; exact Bool.noConfusion good.1
  | some ek =>
    obtain ⟨e, k⟩ := ek
    rw [hl] at good
    dsimp only at good ⊢
    cases h1 : fr.cells[e]? with
    | none => rw [h1] at good; exact Bool.noConfusion good.1
    | some source =>
    cases h2 : t.actions[k]? with
    | none => rw [h1, h2] at good; exact Bool.noConfusion good.1
    | some a =>
    have h3 : stabs[e]? = some (stabilizer t source) := by rw [hs, Array.getElem?_map, h1]; rfl
    rw [h1, h2, h3] at good
    rw [h3]
    dsimp only at good ⊢
    obtain ⟨K, rfl, hK⟩ := action_at ready h2
    by_cases eq : shift (action K) source = shift (action F) (cellAt x)
    swap
    · rw [ite_eq_right eq] at good
      exact Bool.noConfusion good.1
    rw [ite_eq_left eq] at good ⊢
    obtain ⟨rfl, fix⟩ := orbit_unique sound h1 home eq
    rw [ite_eq_right (by omega)] at good ⊢
    obtain ⟨g, hg, hg'⟩ : ∃ g, t.frames[g]? = some (frameRow (K⁻¹*F)) ∧
        t.actions[g]? = some (action (K⁻¹*F)) := by
      obtain ⟨g, hg⟩ := List.mem_iff_getElem?.mp (frame_mem (K⁻¹*F))
      refine ⟨g, ?_, ?_⟩
      · rw [ready.frames, List.getElem?_toArray, frameList, List.getElem?_map, hg]
        rfl
      · rw [ready.actions, List.getElem?_toArray, actions, List.getElem?_map, hg]
        rfl
    have member : g ∈ stabilizer t source := by
      refine List.mem_filter.mpr ⟨List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hg').1, ?_⟩
      rw [hg']
      exact decide_eq_true fix
    obtain ⟨b, f1, f2⟩ := (foldl_visit Follows.refl Follows.trans
      (addRoute_follows ready fr hf c shiftBy tail e k) (stabilizer t source) st).2 g member
    have g2 := (f2 good).1
    have wb := ((f1 (addRoute_follows ready fr hf c shiftBy tail e k b g g2).1).2 w).1
    have hF : t.frames[t.product.getD (384*k + g) 0]? = some (frameRow F) := by
      rw [ready.product k g _ _ hK hg, mul_inv_cancel_left]
    have holds := addRoute_hit ready hf c shiftBy hF hy inv hi codes dec g2.2 wb
    have wb' := ((addRoute_follows ready fr hf c shiftBy tail e k b g g2).2 wb).1
    exact ((f2 good).2 wb').2 _ holds

theorem records_hit {t : Tables} {words targets : List Row} (ready : Ready t words targets)
    {fr : Frontier} (sound : Sound t fr) (locate : Cell → Option (Nat × Nat))
    {stabs : Array (List Nat)} (hs : stabs = fr.cells.map (stabilizer t))
    {fwds : Array ByteArray} (hf : fwds = t.frames.map fun f => rowBytes f.fwd)
    (shiftBy : UInt64) {c : Cell} {init : Progress}
    (good : (records t fr locate stabs fwds shiftBy c init).ok = true ∧
      (records t fr locate stabs fwds shiftBy c init).bins ≠ #[])
    (w : Whole init.bins ∧ init.tab.size = 8192)
    {F : Frame} {x y : State} {r : Row} (hx : x ∈ Parents t fr) (hr : r ∈ words)
    (hy : Represents r y) (hc : cellAt (image F x * y) = c) :
    Holds shiftBy (records t fr locate stabs fwds shiftBy c init).bins
      (recKey c (sites (image F x * y))) := by
  subst hc
  obtain ⟨n, tail, ht, rfl, inv⟩ := ready.tails r hr
  have step := addTail_follows ready fr locate stabs hf (cellAt (image F x * y)) shiftBy
  obtain ⟨b, f1, f2⟩ := (iter_visit Follows.refl Follows.trans step t.tails.size 0 init).2 n
    (Nat.zero_le _) (by have := (Array.getElem?_eq_some_iff.mp ht).1; omega)
  have g2 := (f2 good).1
  have wb := ((f1 (step n b g2).1).2 w).1
  have holds := addTail_hit ready sound locate hs hf shiftBy hx ht hy inv g2 wb
  exact ((f2 good).2 ((step n b g2).2 wb).1).2 _ holds

/-! ### The search excludes the target -/

theorem image_word (f : Frame) (w : List Letter) :
    ∃ v : List Letter, v.length ≤ w.length ∧ image f (endpoint w) = endpoint v := by
  have b : WordBound referenceMoves w.length (endpoint w).val := by
    refine ⟨w.map move, ?_, by rw [List.length_map], rfl⟩
    intro m hm
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hm
    exact move_mem j
  obtain ⟨v, hv, e⟩ := exists_turnWord
    ((reference_reframe_metric_iff f (endpoint w) (word_fixes w) w.length).mpr b)
  exact ⟨v, hv, Subtype.ext e.symm⟩

/-- Representatives of a ball followed by all short words. -/
def Extend (s : Set State) (n : Nat) : Set State :=
  {x | ∃ p ∈ s, ∃ w : List Letter, w.length ≤ n ∧ x = p * endpoint w}

/-- Split a word after its first m letters, and undo the second factor
after choosing the frame for the first. -/
theorem Covers.extend {s : Set State} {m n : Nat} (cover : Covers s m) :
    Covers (Extend s n) (m+n) := by
  intro w hw
  obtain ⟨f, hf⟩ := cover (w.take m) (by rw [List.length_take]; omega)
  have short : (w.drop m).length ≤ n := by rw [List.length_drop]; omega
  obtain ⟨v, hv, ev⟩ := inverse_word (w.drop m) _ short
  obtain ⟨k, hk⟩ := image_mul f (endpoint w) (endpoint v)
  have split : endpoint w * endpoint v = endpoint (w.take m) := by
    apply Subtype.ext
    change wordPerm w * wordPerm v = wordPerm (w.take m)
    rw [ev, mul_inv_eq_iff_eq_mul, ← wordPerm_append, List.take_append_drop]
  obtain ⟨u, hu, eu⟩ := image_word f v
  obtain ⟨z, hz, ez⟩ := inverse_word u _ (hu.trans hv)
  refine ⟨k, _, hf, z, hz, ?_⟩
  have inv : endpoint z = (endpoint u)⁻¹ := Subtype.ext ez
  rw [← split, hk, eu, inv, mul_inv_cancel_right]

theorem cellPass_spec {t : Tables} {fr : Frontier} {locate : Cell → Option (Nat × Nat)}
    {stabs : Array (List Nat)} {fwds : Array ByteArray} {logBins room : Nat} {c : Cell}
    (pass : cellPass t fr locate stabs fwds logBins room c = true) :
    ∃ init : Progress, Whole init.bins ∧ init.tab.size = 8192 ∧ slotsOk c = true ∧
      let st := records t fr locate stabs fwds (64 - logBins).toUInt64 c init
      st.ok = true ∧ st.bins ≠ #[] ∧
        st.bins.all (fun b => binPass t.masks t.inv b (slotsFor b.size)) = true := by
  simp only [cellPass, Bool.and_eq_true, beq_iff_eq] at pass
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := pass
  refine ⟨_, ?_, ?_, h1, h2, ?_, h4⟩
  · intro i b hb
    obtain ⟨hi, e⟩ := Array.getElem?_eq_some_iff.mp hb
    rw [Array.getElem_ofFn] at e
    rw [← e]
    rfl
  · exact Array.size_replicate
  · intro e
    rw [e] at h3
    exact absurd h3.symm (Nat.ne_of_gt (Nat.two_pow_pos _))

/-- A passing cell has no pair of records related by a target image. -/
theorem cell_sound {t : Tables} {words targets : List Row} (ready : Ready t words targets)
    {fr : Frontier} (sound : Sound t fr) {locate : Cell → Option (Nat × Nat)}
    {logBins room : Nat} {c : Cell}
    (pass : cellPass t fr locate (fr.cells.map (stabilizer t)) (t.frames.map fun f => rowBytes f.fwd)
      logBins room c = true)
    {F G : Frame} {p q y z g : State} {r r' r'' : Row} (hp : p ∈ Parents t fr) (hq : q ∈ Parents t fr)
    (hr : r ∈ words) (hy : Represents r y) (hr' : r' ∈ words) (hz : Represents r' z)
    (hg : r'' ∈ targets) (hg' : Represents r'' g)
    (h1 : cellAt (image F p * y) = c) (h2 : cellAt (image G q * z) = c) :
    image F p * y ≠ g * (image G q * z) := by
  intro eq
  obtain ⟨init, w1, w2, slots, ok, ne, all⟩ := cellPass_spec pass
  have a := records_hit ready sound locate rfl rfl _ ⟨ok, ne⟩ ⟨w1, w2⟩ hp hr hy h1
  have b := records_hit ready sound locate rfl rfl _ ⟨ok, ne⟩ ⟨w1, w2⟩ hq hr' hz h2
  obtain ⟨tw, hm⟩ := ready.targets _ hg
  have split : sites (image F p * y) = r''.get ∘ sites (image G q * z) := by
    funext s
    rw [eq, Function.comp_apply, rep_sites hg', sites, sites, sites, index_site]
    rfl
  rw [split] at a
  exact no_match ready.inv all tw slots hm (h2 ▸ sites_inCell _) (sites_rigid _) a b

/-- All run-time checks for the target, with the cells in `cs`. -/
theorem noMatch_of_pass {t : Tables} (fr : Frontier) (locate : Cell → Option (Nat × Nat))
    (logBins : Nat) (room : Cell → Nat) {n : Nat}
    (tables : tablesOk t frameList.toArray actions.toArray ((wordsUpTo n).map row) targetRows = true)
    (frontier : frontierOk t fr = true)
    (listed : ∀ k ∈ catalog, ∃ c ∈ fr.cells, c.code = k)
    (pass : ∀ c ∈ fr.cells, cellPass t fr locate (fr.cells.map (stabilizer t))
      (t.frames.map fun f => rowBytes f.fwd) logBins (room c) c = true) :
    NoMatch (Extend (Parents t fr) n) := by
  have ready := tablesOk_spec tables
  have sound := frontierOk_spec ready frontier
  rintro _ ⟨p, hp, v, hv, rfl⟩ _ ⟨q, hq, w, hw, rfl⟩ a b canon same k eq
  obtain ⟨F, hF⟩ := image_mul a p (endpoint v)
  obtain ⟨G, hG⟩ := image_mul b q (endpoint w)
  obtain ⟨v', hv', ev⟩ := image_word a v
  obtain ⟨w', hw', ew⟩ := image_word b w
  have mem := catalog_complete _ (normalize_fixes_reference _) canon
  obtain ⟨c, hc, ec⟩ := listed _ mem
  have code_at (x : State) : (cellAt x).code = code (pattern x) := by
    rw [cellAt, Cell.code, bytes_partners, bits_colors]
    rfl
  have h2 : cellAt (image b (q * endpoint w)) = c :=
    Cell.code_injective ((code_at _).trans ec.symm)
  have h1 : cellAt (image a (p * endpoint v)) = c :=
    Cell.code_injective ((code_at _).trans (same.trans ec.symm))
  rw [hF, ev] at h1
  rw [hG, ew] at h2
  rw [hF, ev, hG, ew] at eq
  exact cell_sound ready sound (pass c hc) hp hq
    (List.mem_map_of_mem (mem_wordsUpTo (hv'.trans hv))) (row_rep v')
    (List.mem_map_of_mem (mem_wordsUpTo (hw'.trans hw))) (row_rep w')
    (target_mem k) (imageRow_rep (row_rep target) k) h1 h2 eq

/-- The bound from a covered frontier and passing checks. -/
theorem exclusion_of_pass {t : Tables} (fr : Frontier) (locate : Cell → Option (Nat × Nat))
    (logBins : Nat) (room : Cell → Nat) {m n : Nat} (cover : Covers (Parents t fr) m)
    (tables : tablesOk t frameList.toArray actions.toArray ((wordsUpTo n).map row) targetRows = true)
    (frontier : frontierOk t fr = true)
    (listed : ∀ k ∈ catalog, ∃ c ∈ fr.cells, c.code = k)
    (pass : ∀ c ∈ fr.cells, cellPass t fr locate (fr.cells.map (stabilizer t))
      (t.frames.map fun f => rowBytes f.fwd) logBins (room c) c = true) :
    ¬STMWithin ((m+n)+(m+n)) (wordPerm target) :=
  exclusion_within (Covers.extend cover) (noMatch_of_pass fr locate logBins room tables frontier listed pass)

/-! ### The ball of midpoints -/

/-- The image of a product by f, when its factors are given by k and y. -/
theorem image_swap {f k : Frame} {x y z : State} (hy : FixesReference y.val)
    (e : y.val * f.sitePerm = k.sitePerm * z.val) : image f (x*z) = image k x * y := by
  let r := (referencePose (reframeState f z))⁻¹
  have rot : r.sitePerm = restoreReference (reframeState f z) := Frame.siteHom.map_inv _
  have mul : (r*f).sitePerm = r.sitePerm * f.sitePerm := Frame.siteHom.map_mul r f
  have img : (image f z).val = (r*f).sitePerm * z.val * f.sitePerm⁻¹ := by
    rw [mul, rot]
    change restoreReference _ * reframing f z.val = _
    simp [mul_assoc]
  have yv : y.val = k.sitePerm * z.val * f.sitePerm⁻¹ := by
    rw [← e, mul_inv_cancel_right]
  have same : r*f = k := by
    have inv : (r*f)⁻¹ = k⁻¹ := by
      refine Frame.determined_at _ _ referenceCorner fun a => ?_
      have h1 := normalize_fixes_reference (reframeState f z) a
      have h1 : (image f z).val (referenceCorner, a) = (referenceCorner, a) := h1
      have h2 := hy a
      have i1 : ((r*f)⁻¹).sitePerm = (r*f).sitePerm⁻¹ := Frame.siteHom.map_inv _
      have i2 : (k⁻¹).sitePerm = k.sitePerm⁻¹ := Frame.siteHom.map_inv _
      rw [i1, i2]
      rw [img] at h1
      rw [yv] at h2
      have a1 : (r*f).sitePerm⁻¹ (referenceCorner, a) = (z.val * f.sitePerm⁻¹) (referenceCorner, a) :=
        Equiv.Perm.inv_eq_iff_eq.mpr h1.symm
      have a2 : k.sitePerm⁻¹ (referenceCorner, a) = (z.val * f.sitePerm⁻¹) (referenceCorner, a) :=
        Equiv.Perm.inv_eq_iff_eq.mpr h2.symm
      rw [a1, a2]
    exact inv_inj.mp inv
  have ey : image f z = y := Subtype.ext (by rw [img, same, yv])
  refine (image_mul_at f x z).trans ?_
  change image (r*f) x * image f z = _
  rw [same, ey]

/-- Contributions of the stored words. -/
def Layers.part (l : Layers) (h p : Label) (a b : Nat) : Key :=
  let e := (256 * h.val + 16 * p.val + 4 * a + b).toUSize
  ⟨word l.his e, word l.los e⟩

theorem Layers.parts (l : Layers) : Parts l.his l.los l.part := by
  intro h p a b _ _ e he
  rw [Layers.part, ← he, toUSize_toNat]
  exact ⟨rfl, rfl⟩

/-- The rotation rows of proper frames. -/
def properRows : List Row :=
  (frames.filter fun f => f.determinant = 1).map fun f => (frameRow f).fwd

structure Steps (t : Tables) (l : Layers) : Prop where
  covered : ∀ w : List Letter, w.length ≤ 1 → ∃ (z : Nat) (tail : FrameRow), l.tails[z]? = some tail ∧
    tail.fwd = row w
  tail : ∀ (y : Nat) (tail : FrameRow), l.tails[y]? = some tail →
    (∃ w, tail.fwd = row w) ∧ ∀ s, tail.bwd.get (tail.fwd.get s) = s
  swap : ∀ (z f : Nat) (z' f' : FrameRow), l.tails[z]? = some z' → t.frames[f]? = some f' →
    ∃ k y : FrameRow, t.frames[l.swap.getD (384*z + f) 0 / 128]? = some k ∧
      l.tails[l.swap.getD (384*z + f) 0 % 128]? = some y ∧
      ∀ s, y.fwd.get (f'.fwd.get s) = k.fwd.get (z'.fwd.get s)
  same : ∀ (x : State) (h : Label) (u : Nat), u < 192 →
    l.part h (spot (sites x) h) (axis0 (sites x) h) (axis1 (sites x) h) =
      ⟨word l.rowHi (256*h.val + u).toUSize, word l.rowLo (256*h.val + u).toUSize⟩ →
    ∀ a : Fin 4, sites x ⟨4*h.val + a.val, by omega⟩ = (rotAt t u).get ⟨4*h.val + a.val, by omega⟩

theorem layersOk_spec {t : Tables} {l : Layers}
    (ok : layersOk t l ((wordsUpTo 1).map row) properRows = true) : Steps t l := by
  simp only [layersOk, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := ok
  refine ⟨fun w hw => ?_, fun y tail hy => ?_, fun z f z' f' hz hf => ?_, fun x h u hu eq a => ?_⟩
  · obtain ⟨i, hi, e⟩ := Array.any_eq_true.mp (List.all_eq_true.mp h1 _
      (List.mem_map_of_mem (mem_wordsUpTo hw)))
    exact ⟨i, _, Array.getElem?_eq_getElem hi, of_decide_eq_true e⟩
  · obtain ⟨hl, rfl⟩ := Array.getElem?_eq_some_iff.mp hy
    have h := Array.all_eq_true.mp h2 y hl
    rw [Bool.and_eq_true] at h
    obtain ⟨r, hr, e⟩ := List.any_eq_true.mp h.1
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hr
    exact ⟨⟨w, of_decide_eq_true e⟩, fun s =>
      beq_iff_eq.mp (List.all_eq_true.mp h.2 s (List.mem_finRange s))⟩
  · have h := List.all_eq_true.mp (List.all_eq_true.mp h3 z
      (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hz).1)) f
      (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hf).1)
    rw [hz, hf] at h
    cases hk : t.frames[l.swap.getD (384*z + f) 0 / 128]? with
    | none => rw [hk] at h; exact Bool.noConfusion h
    | some k =>
      cases hy : l.tails[l.swap.getD (384*z + f) 0 % 128]? with
      | none => rw [hk, hy] at h; exact Bool.noConfusion h
      | some y =>
        rw [hk, hy] at h
        exact ⟨k, y, rfl, rfl, fun s =>
          beq_iff_eq.mp (List.all_eq_true.mp h s (List.mem_finRange s))⟩
  · obtain ⟨F, hF, rigid⟩ := reachable_locallyRigid x.val x.property (cornerFromIndex h)
    have at_ (a : Fin 4) : sites x ⟨4*h.val + a.val, by omega⟩ =
        (frameRow F).fwd.get ⟨4*h.val + a.val, by omega⟩ := by
      simp only [sites, frameRow, get_of, site_at, rigid]
    have mem : (frameRow F).fwd ∈ properRows :=
      List.mem_map.mpr ⟨F, List.mem_filter.mpr ⟨frame_mem F, decide_eq_true hF⟩, rfl⟩
    have check := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h4 _ mem) h
      (List.mem_finRange h)) u (List.mem_range.mpr hu)
    have index : 256*h.val + 4*((frameRow F).fwd.get ⟨4*h.val, by omega⟩).val +
        ((frameRow F).fwd.get ⟨4*h.val+1, by omega⟩).val % 4 =
        256 * h.val + 16 * (spot (sites x) h).val + 4 * axis0 (sites x) h + axis1 (sites x) h := by
      have a0 : sites x ⟨4*h.val, by omega⟩ = _ := at_ 0
      have a1 : sites x ⟨4*h.val + 1, by omega⟩ = _ := at_ 1
      simp only [spot, axis0, axis1, a0, a1]
      change _ = 256 * h.val + 16 * (((frameRow F).fwd.get ⟨4*h.val, _⟩).val / 4) +
        4 * (((frameRow F).fwd.get ⟨4*h.val, _⟩).val % 4) + ((frameRow F).fwd.get ⟨4*h.val+1, _⟩).val % 4
      omega
    rw [index] at check
    have e1 := congrArg Key.hi eq
    have e2 := congrArg Key.lo eq
    simp only [Layers.part] at e1 e2
    rw [e1, e2, beq_self_eq_true, beq_self_eq_true] at check
    have := beq_iff_eq.mp (List.all_eq_true.mp check a (List.mem_finRange a))
    rw [at_ a, this]

theorem supply_at (f tail : FrameRow) (b : Label) :
    siteOf tail.bwd (siteOf f.fwd (4*b.val)) / 4 = (supply f tail b).val := by
  rw [siteOf_lt f.fwd (by omega), siteOf_lt _ (Fin.isLt _)]
  rfl

theorem confirm_spec {t : Tables} (ht : Turns t) (hr : Rigid t) {l : Layers} (steps : Steps t l)
    {tab : Array Nat} {f : Frame} {tail : FrameRow} {y : State} (hy : Represents tail.fwd y)
    (inv : ∀ s, tail.bwd.get (tail.fwd.get s) = s)
    (filled : Filled tab (fun b u => if h : b < 16 then entry l.part t (frameRow f) tail ⟨b, h⟩ u
      else default) fun _ _ => True)
    {data next : ByteArray} {p q : Nat} {x : State} (codes : ∀ b < 16, codeAt data p b < 192)
    (dec : Decodes t data p x)
    (ok : confirm l t.quotient data next tab (frameRow f) tail
      (siteOf (frameRow f).bwd 60 / 4).toUSize p.toUSize q.toUSize = true) :
    Decodes t next q (image f x * y) := by
  rw [lead_site] at ok
  obtain ⟨bij, term⟩ := record_term ht hr l.part hy inv codes dec
  intro h a
  obtain ⟨b, rfl⟩ := bij.2 h
  have check := every_spec ok b.val (Nat.zero_le _) (by omega)
  have ix : (256 * (supply (frameRow f) tail b).val).toUSize +
      byte next (q.toUSize + (supply (frameRow f) tail b).val.toUSize) =
      (256 * (supply (frameRow f) tail b).val + codeAt next q (supply (frameRow f) tail b).val).toUSize := by
    rw [toUSize_add, codeAt, toUSize_toNat, toUSize_add]
  have succ (n : Nat) : n.toUSize + 1 = (n+1).toUSize := (toUSize_add n 1).symm
  dsimp only at check
  rw [supply_at, ix, entry_index, succ] at check
  have get := filled.2 b.val b.isLt _
    (ht.quotient _ (codes _ (lead f).isLt) _ (codes _ b.isLt)).1 trivial
  have pick (u : Nat) : (if h : b.val < 16 then entry l.part t (frameRow f) tail ⟨b.val, h⟩ u
      else default) = entry l.part t (frameRow f) tail b u := dite_eq_left b.isLt
  simp only [pick] at get
  rw [get.1, get.2, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq,
    term b, decide_eq_true_eq, ← toUSize_add] at check
  obtain ⟨⟨small, c1⟩, c2⟩ := check
  have same := steps.same (image f x * y) (supply (frameRow f) tail b) _ 
    ((USize.lt_iff_toNat_lt.mp small).trans_eq (usz (r := 192) (by decide)))
    (by rw [Key.mk.injEq]; exact ⟨c1, c2⟩) a
  refine Eq.trans ?_ (congrArg siteFromIndex same)
  rw [sites, index_site, site_at]

/-- A stride coprime to n visits every residue. -/
theorem stride_hits {stride n : Nat} (h : Nat.gcd stride n = 1) (e : Nat) (he : e < n) :
    ∃ i < n, i * stride % n = e := by
  obtain ⟨m, hm, eq⟩ := Nat.exists_mul_mod_eq_of_coprime e h (by omega)
  exact ⟨m, hm, by rw [Nat.mul_comm, eq, Nat.mod_eq_of_lt he]⟩

/-- An accepted parent and tail have a common image in the next frontier. -/
theorem reach_spec {t : Tables} {words targets : List Row} (ready : Ready t words targets) {l : Layers}
    (steps : Steps t l) {fr new : Frontier} {e z e' : Nat} {cands : List Nat}
    (ok : reach t l fr new e z e' cands = true) {tail : FrameRow} (hz : l.tails[z]? = some tail)
    {i : Nat} (hi : i < fr.count.getD e 0) {x s : State} (hs : Represents tail.fwd s)
    (codes : ∀ b < 16, codeAt fr.data (fr.start.getD e 0 + 16*i) b < 192)
    (dec : Decodes t fr.data (fr.start.getD e 0 + 16*i) x) :
    ∃ f, image f (x*s) ∈ Parents t new := by
  unfold reach at ok
  dsimp only at ok
  rw [Bool.and_eq_true] at ok
  have h := every_spec ok.2 i (Nat.zero_le _) (by omega)
  obtain ⟨⟨k, y, tab⟩, mem, h⟩ := List.any_eq_true.mp h
  obtain ⟨f, hf, made⟩ := List.mem_filterMap.mp mem
  have lt := of_decide_eq_true (List.all_eq_true.mp ok.1 f hf)
  have at_ := Array.getElem?_eq_getElem lt
  obtain ⟨F, eF⟩ := frame_at ready.frames at_
  obtain ⟨k', y', hk, hy, row⟩ := steps.swap z f _ _ hz at_
  rw [hk, hy] at made
  obtain ⟨rfl, rfl, rfl⟩ : k' = k ∧ y' = y ∧ _ = tab := by
    simpa only [Option.some.injEq, Prod.mk.injEq] using made
  obtain ⟨K, rfl⟩ := frame_at ready.frames hk
  obtain ⟨⟨w, hw⟩, inv⟩ := steps.tail _ _ hy
  have rep : Represents y'.fwd (endpoint w) := hw ▸ row_rep w
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨blank, eb, size⟩ : ∃ a, a = Array.replicate 8192 0 ∧ a.size = 8192 :=
    ⟨_, rfl, Array.size_replicate⟩
  dsimp only at h
  rw [← eb] at h
  have filled := routeTable_spec ready.turns l.parts (frameRow K) y' size
  generalize USize.toNat (seek _ _ _ _ _ _) = m at h
  generalize routeTable t l.his l.los (frameRow K) y' (rowBytes (frameRow K).fwd) blank = tab at h filled
  have stored := confirm_spec (p := fr.start.getD e 0 + 16*i) ready.turns ready.rigid steps rep inv
    filled codes dec h.2
  refine ⟨F, e', m, h.1, ?_⟩
  rw [image_swap (f := F) (k := K) (y := endpoint w) (word_fixes w) ?_]
  · exact stored
  · refine Equiv.ext fun p => ?_
    have r := congrArg siteFromIndex (row (siteToIndex p))
    rw [eF, ← rep, frame_fwd, frame_fwd, ← hs, index_site] at r
    exact r

theorem layerOk_spec {t : Tables} {words targets : List Row} (ready : Ready t words targets) {l : Layers}
    (steps : Steps t l) {fr new : Frontier} (ok : layerOk t l fr new = true) {n : Nat}
    (cover : Covers (Parents t fr) n) : Covers (Parents t new) (n+1) := by
  intro w hw
  obtain ⟨f, p, ⟨e, i, hi, dec⟩, v, hv, eq⟩ := Covers.extend (n := 1) cover w hw
  obtain ⟨z, tail, hz, row⟩ := steps.covered v hv
  have lt : e < fr.count.size := by
    by_contra n
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)] at hi
    exact Nat.not_lt_zero _ hi
  have h := everyTask_spec ok e lt
  rw [Bool.or_eq_true, beq_iff_eq] at h
  have h := h.resolve_left (by omega)
  rw [Bool.and_eq_true] at h
  have codes (b : Nat) (hb : b < 16) : codeAt fr.data (fr.start.getD e 0 + 16*i) b < 192 :=
    (USize.lt_iff_toNat_lt.mp (of_decide_eq_true
      (every_spec (every_spec h.1 i (Nat.zero_le _) (by omega)) b (Nat.zero_le _) (by omega)))).trans_eq
      (usz (r := 192) (by decide))
  have h := every_spec h.2 z (Nat.zero_le _) (by have := (Array.getElem?_eq_some_iff.mp hz).1; omega)
  obtain ⟨g, hg⟩ := reach_spec ready steps h hz hi (row ▸ row_rep v) codes dec
  exact ⟨g*f, by rw [← image_comp, eq]; exact hg⟩

theorem startOk_spec {t : Tables} {fr : Frontier} (ok : startOk t fr = true) :
    Covers (Parents t fr) 0 := by
  apply covers_zero
  obtain ⟨e, -, h⟩ := List.any_eq_true.mp ok
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨e, 0, h.1, fun b a => ?_⟩
  have h := beq_iff_eq.mp (List.all_eq_true.mp h.2 ⟨4*b.val + a.val, by omega⟩ (List.mem_finRange _))
  have d : (4*b.val + a.val) / 4 = b.val := by omega
  simp only [d] at h
  change (cornerFromIndex b, a) = siteFromIndex ((rotAt t (byte fr.data
    (fr.start.getD e 0 + 16*0 + b.val).toUSize).toNat).get ⟨4*b.val + a.val, _⟩)
  rw [Nat.mul_zero, Nat.add_zero, h, site_at]

/-- However the frontiers were proposed, the checks prove that they cover the ball. -/
theorem climb_covers {t : Tables} {words targets : List Row} (ready : Ready t words targets) {l : Layers}
    (steps : Steps t l) {base : Frontier} {grow : Frontier → Frontier} : ∀ {n : Nat} {fr : Frontier},
    climb t l base grow n = some fr → Covers (Parents t fr) n
  | 0, fr, h => by
    unfold climb at h
    split at h
    · rename_i ok
      exact Option.some.inj h ▸ startOk_spec ok
    · exact absurd h (by simp)
  | n+1, fr, h => by
    unfold climb at h
    split at h
    · exact absurd h (by simp)
    · rename_i old hold
      dsimp only at h
      split at h
      · rename_i ok
        exact Option.some.inj h ▸ layerOk_spec ready steps ok (climb_covers ready steps hold)
      · exact absurd h (by simp)

/-- The exclusion follows from evaluating `prepare` and searching every cell.
The cells may be split into ranges with a theorem for each. -/
theorem exclusion_of_ranges {t : Tables} {l : Layers} {base : Frontier} {grow : Frontier → Frontier}
    (locate : Cell → Option (Nat × Nat)) (logBins : Nat) (room : Cell → Nat)
    (heavy : Array Bool) (lanes stride : Nat) {m n total : Nat}
    (ranges : ∀ e < total, ∃ lo k, lo ≤ e ∧ e < lo + k ∧
      ((prepare t l base grow m total frameList.toArray actions.toArray ((wordsUpTo n).map row) targetRows
        ((wordsUpTo 1).map row) properRows catalog.mergeSort).any
          fun fr => rangePass t fr locate logBins room heavy lanes stride lo k) = true)
    (nonempty : 0 < total) : ¬STMWithin ((m+n)+(m+n)) (wordPerm target) := by
  obtain ⟨_, _, -, -, h⟩ := ranges 0 nonempty
  generalize hp : prepare t l base grow m total frameList.toArray actions.toArray
    ((wordsUpTo n).map row) targetRows ((wordsUpTo 1).map row) properRows catalog.mergeSort = made
    at ranges h
  cases made with
  | none => exact Bool.noConfusion h
  | some fr =>
    clear h
    unfold prepare at hp
    split at hp
    swap
    · exact absurd hp (by simp)
    rename_i ok
    rw [Bool.and_eq_true] at ok
    split at hp
    · exact absurd hp (by simp)
    rename_i made climbed
    split at hp
    swap
    · exact absurd hp (by simp)
    rename_i good
    obtain rfl := Option.some.inj hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at good
    obtain ⟨⟨frontier, size⟩, codes⟩ := good
    have ready := tablesOk_spec ok.1
    refine exclusion_of_pass made locate logBins room
      (climb_covers ready (layersOk_spec ok.2) climbed) ok.1 frontier (fun k hk => ?_) fun c hc => ?_
    · rw [← List.mem_mergeSort (le := fun a b => decide (a ≤ b)), ← codes] at hk
      obtain ⟨c, hc, e⟩ := List.mem_map.mp hk
      exact ⟨c, Array.mem_toList_iff.mp hc, e⟩
    · obtain ⟨e, he, rfl⟩ := Array.mem_iff_getElem.mp hc
      obtain ⟨lo, k, h1, h2, pass⟩ := ranges e (by omega)
      have pass : rangePass t made locate logBins room heavy lanes stride lo k = true := pass
      simp only [rangePass, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at pass
      obtain ⟨⟨coprime, some⟩, pass⟩ := pass
      obtain ⟨i, hi, hie⟩ := stride_hits coprime (e-lo) (by omega)
      have place : lo + i * stride % k = e := by omega
      have light := everyTask_spec pass (lanes + i) (by omega)
      have lane := everyTask_spec pass (i % lanes) (by have := Nat.mod_lt i (by omega : 0 < lanes); omega)
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left] at light
      rw [ite_eq_left (Nat.mod_lt i (by omega))] at lane
      have lane := every_spec lane i (Nat.zero_le _) (by omega)
      simp only [place, Array.getElem?_eq_getElem he, beq_self_eq_true, Bool.and_true] at light lane
      cases mark : heavy.getD e false
      · simpa only [mark, Bool.false_or] using light
      · simpa only [mark, Bool.not_true, Bool.false_or] using lane

/-! ### The complete computation

Everything is rebuilt from the definitions of the turns, so that one Boolean
depends on no file. -/

/-- The rows of all short words, without repetition. -/
def tailFrames (n : Nat) : Array FrameRow := Id.run do
  let mut seen : Std.HashMap Nat Unit := {}
  let mut out := #[]
  for w in wordsUpTo n do
    let r := row w
    let k := key r.get
    unless seen.contains k do
      seen := seen.insert k ()
      out := out.push ⟨r, inverseRow r⟩
  return out

def cellList : Array Cell :=
  (catalog.mergeSort.map fun c =>
    (⟨Vector.ofFn fun i => (c / 256^16).testBit i.val,
      Vector.ofFn fun i => ⟨c / 256^i.val % 16, Nat.mod_lt _ (by decide)⟩⟩ : Cell)).toArray

def rotationFrames : Array FrameRow :=
  ((frames.filter fun f => f.determinant = 1).map frameRow).toArray

/-- The cells with more than 100 million records, and a few near them. -/
def largestCells : List Nat :=
  [0, 143, 148, 219, 227, 141135, 141151, 141154, 141224, 141370, 141390, 141493, 141530,
    141547, 141570, 141579, 141581, 167704, 188618] ++ List.range' 190387 320

/-- Build and check the ball of radius m, then search `size` cells from `lo` with
tails of length n. The numbers of states, bins and records are allocation hints.
The cells in `heavy` are searched in `lanes` sequences, to bound the memory. -/
def attempt (m n total states logBins room : Nat) (heavy : List Nat) (lanes stride lo size : Nat) : Bool :=
  let marks := heavy.foldl (fun a e => a.setIfInBounds e true) (Array.replicate total false)
  let t := makeTables frameList.toArray rotationFrames (tailFrames n) targetRows
  let cells := cellList
  let inverse := invIndex t
  let locate := (makeHints t cells).locate t inverse
  let l := makeLayers t (tailFrames 1) cells locate inverse
  (prepare t l (baseFrontier t cells) (l.grow t states) m total frameList.toArray actions.toArray
    ((wordsUpTo n).map row) targetRows ((wordsUpTo 1).map row) properRows catalog.mergeSort).any
      fun fr => rangePass t fr locate logBins (fun _ => room) marks lanes stride lo size

/-- Successful attempts on ranges containing every cell exclude the target. -/
theorem exclusion_of_attempts {m n total states logBins room lanes stride : Nat} {heavy : List Nat}
    (nonempty : 0 < total)
    (ranges : ∀ e < total, ∃ lo size, lo ≤ e ∧ e < lo + size ∧
      attempt m n total states logBins room heavy lanes stride lo size = true) :
    ¬STMWithin ((m+n)+(m+n)) (wordPerm target) :=
  exclusion_of_ranges (t := makeTables frameList.toArray rotationFrames (tailFrames n) targetRows)
    (l := _) (base := _) (grow := _) _ logBins (fun _ => room) _ lanes stride (fun e he => by
      obtain ⟨lo, size, h1, h2, h⟩ := ranges e he
      refine ⟨lo, size, h1, h2, ?_⟩
      unfold attempt at h
      exact h) nonempty

end GodsNumber.STM17.Antipodal
