module

public import STM17.Model
public import Mathlib.Tactic

@[expose] public section

/-! Geometric lemmas for the proof of the bound. -/

namespace GodsNumber

variable {X : Type*}

@[simp] theorem invariantPart_apply (q : Equiv.Perm X) (P : X → Prop) [DecidablePred P]
    (h : ∀ x, P (q x) ↔ P x) (x : X) :
    invariantPart q P h x = (if P x then q x else x) := rfl

/-- Restriction commutes with relabelling, provided the selected part is relabelled too. -/
theorem invariantPart_conjugate (f q : Equiv.Perm X)
    (P Q : X → Prop) [DecidablePred P] [DecidablePred Q]
    (hP : ∀ x, P (q x) ↔ P x)
    (hQ : ∀ x, Q ((f * q * f⁻¹) x) ↔ Q x)
    (hPQ : ∀ x, Q (f x) ↔ P x) :
    f * invariantPart q P hP * f⁻¹ = invariantPart (f * q * f⁻¹) Q hQ := by
  ext x
  have hPQ' : Q x ↔ P (f⁻¹ x) := by simpa using hPQ (f⁻¹ x)
  simp only [Equiv.Perm.inv_def] at hPQ'
  by_cases hx : Q x
  · simp [Equiv.Perm.mul_apply, hx, hPQ'.mp hx]
  · have hp : ¬P (f.symm x) := by simpa [hPQ'] using hx
    simp [Equiv.Perm.mul_apply, hx, hp]

end GodsNumber

namespace GodsNumber.Geometry

/-- Compare frames through their coordinate images.  Avoid dependent structure
casts so finite certificate checks can reduce entirely in the kernel. -/
instance : DecidableEq Frame := fun f g =>
  decidable_of_iff ((∀ a, f.axes a = g.axes a) ∧ (∀ a, f.flip a = g.flip a))
    ⟨fun h => Frame.ext (Equiv.ext h.1) (funext h.2),
      fun h => ⟨fun a => congrArg (fun k : Frame => k.axes a) h,
        fun a => congrArg (fun k : Frame => k.flip a) h⟩⟩

namespace Frame

def coordinateData : Frame ≃ (Equiv.Perm Axis × (Axis → Bool)) where
  toFun f := (f.axes, f.flip)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype Frame := Fintype.ofEquiv _ coordinateData.symm

theorem card_frames : Fintype.card Frame = 384 := by
  rw [Fintype.card_congr coordinateData]
  norm_num [Fintype.card_perm, Fintype.card_fun]

theorem card_corners : Fintype.card Corner = 16 := by decide
theorem card_sticker_sites : Fintype.card StickerSite = 64 := by decide

def faceHom : Frame →* Equiv.Perm Face where
  toFun := facePerm
  map_one' := by ext x <;> simp [facePerm]
  map_mul' f g := by ext x <;> simp [facePerm]

/-- The pose of the four stickers of any one piece determines its rigid frame. -/
theorem determined_at (f g : Frame) (c : Corner)
    (h : ∀ a : Axis, f.sitePerm (c, a) = g.sitePerm (c, a)) : f = g := by
  have haxes : f.axes = g.axes := by
    apply Equiv.ext
    intro a
    exact congrArg Prod.snd (h a)
  have hcorner : f.cornerPerm c = g.cornerPerm c := congrArg Prod.fst (h 0)
  apply Frame.ext haxes
  funext a
  have hc := congrFun hcorner (f.axes a)
  simpa only [cornerPerm_apply, ← haxes, Equiv.symm_apply_apply, Bool.xor_right_inj] using hc

theorem siteHom_injective : Function.Injective siteHom := by
  intro f g h
  exact determined_at f g (fun _ => true) (fun a =>
    congrArg (fun p : Equiv.Perm StickerSite => p ((fun _ => true), a)) h)

@[simp] theorem mem_proper (f : Frame) : f ∈ proper ↔ determinant f = 1 := Iff.rfl

end Frame

namespace CellTurn

@[simp] theorem perm_apply (t : CellTurn) (x : StickerSite) :
    t.perm x = (if Incident x.1 t.face then t.spin.sitePerm x else x) := rfl

/-- Excluding the identity rigid spin really does exclude an identity move. -/
theorem perm_nontrivial (t : CellTurn) : t.perm ≠ 1 := by
  intro h
  apply t.nontrivial
  let c : Corner := fun _ => t.face.2
  have hc : Incident c t.face := rfl
  apply Frame.determined_at t.spin 1 c
  intro a
  have he := congrArg (fun p : Equiv.Perm StickerSite => p (c, a)) h
  have he' : t.spin.sitePerm (c, a) = (c, a) := by simpa [hc] using he
  exact he'.trans (congrArg (fun p : Equiv.Perm StickerSite => p (c, a))
    Frame.siteHom.map_one.symm)

/-- Reversing a rigid cell turn is another charged cell turn. -/
def inverse (t : CellTurn) : CellTurn where
  face := t.face
  spin := t.spin⁻¹
  proper := Frame.proper.inv_mem t.proper
  fixes := by
    have hfix := congrArg (fun x => t.spin.facePerm⁻¹ x) t.fixes
    change Frame.faceHom (t.spin⁻¹) t.face = t.face
    rw [map_inv]
    change t.spin.facePerm⁻¹ t.face = t.face
    simpa using hfix.symm
  nontrivial := by simpa using t.nontrivial

@[simp] theorem perm_inverse (t : CellTurn) : t.inverse.perm = t.perm⁻¹ := by
  apply Equiv.ext
  intro x
  change (if Incident x.1 t.face then (t.spin⁻¹).sitePerm x else x) =
    (if Incident x.1 t.face then t.spin.sitePerm⁻¹ x else x)
  rw [show (t.spin⁻¹).sitePerm = t.spin.sitePerm⁻¹ from Frame.siteHom.map_inv t.spin]

/-- Conjugating by any signed frame also allows reflections. -/
def reframe (f : Frame) (t : CellTurn) : CellTurn where
  face := f.facePerm t.face
  spin := f * t.spin * f⁻¹
  proper := by
    change Frame.detHom (f * t.spin * f⁻¹) = 1
    have hp : Frame.detHom t.spin = 1 := t.proper
    simp [hp]
  fixes := by
    change Frame.faceHom (f * t.spin * f⁻¹) (Frame.faceHom f t.face) = Frame.faceHom f t.face
    simp only [map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
      Equiv.symm_apply_apply]
    exact congrArg f.facePerm t.fixes
  nontrivial := by
    intro h
    apply t.nontrivial
    have h' := congrArg (fun x : Frame => f⁻¹ * x * f) h
    simpa [mul_assoc] using h'

/-- Geometric relabelling conjugates a local turn to the relabelled local turn. -/
theorem perm_reframe (f : Frame) (t : CellTurn) :
    (t.reframe f).perm = f.sitePerm * t.perm * f.sitePerm⁻¹ := by
  have hspin : (f * t.spin * f⁻¹).sitePerm =
      f.sitePerm * t.spin.sitePerm * f.sitePerm⁻¹ := by
    exact (Frame.siteHom.map_mul (f * t.spin) f⁻¹).trans
      (by rw [Frame.siteHom.map_mul, Frame.siteHom.map_inv]; rfl)
  have hQ : ∀ x, Incident ((f.sitePerm * t.spin.sitePerm * f.sitePerm⁻¹) x).1
      (f.facePerm t.face) ↔ Incident x.1 (f.facePerm t.face) := by
    intro x
    simpa only [reframe, ← hspin] using (t.reframe f).preserves x
  calc
    (t.reframe f).perm = invariantPart (f.sitePerm * t.spin.sitePerm * f.sitePerm⁻¹)
        (fun x => Incident x.1 (f.facePerm t.face)) hQ := by
      apply Equiv.ext
      intro x
      simp only [perm_apply, invariantPart_apply, reframe]
      rw [hspin]
    _ = f.sitePerm * t.perm * f.sitePerm⁻¹ :=
      (invariantPart_conjugate f.sitePerm t.spin.sitePerm
        (fun x => Incident x.1 t.face) (fun x => Incident x.1 (f.facePerm t.face))
        t.preserves hQ (fun x => incident_frame f x.1 t.face)).symm

end CellTurn

theorem moves_inverse_closed (g : StickerPerm) (hg : g ∈ moves) : g⁻¹ ∈ moves := by
  obtain ⟨t, rfl⟩ := hg
  exact ⟨t.inverse, t.perm_inverse⟩

theorem moves_conjugate (f : Frame) (g : StickerPerm) (hg : g ∈ moves) :
    f.sitePerm * g * f.sitePerm⁻¹ ∈ moves := by
  obtain ⟨t, rfl⟩ := hg
  exact ⟨t.reframe f, t.perm_reframe f⟩

theorem rotations_conjugate (f : Frame) (g : StickerPerm) (hg : g ∈ rotations) :
    f.sitePerm * g * f.sitePerm⁻¹ ∈ rotations := by
  obtain ⟨r, hr, rfl⟩ := hg
  refine ⟨f * r * f⁻¹, ?_, ?_⟩
  · change Frame.detHom (f * r * f⁻¹) = 1
    have hp : Frame.detHom r = 1 := hr
    simp [hp]
  · simp only [map_mul, map_inv]; rfl

end GodsNumber.Geometry
