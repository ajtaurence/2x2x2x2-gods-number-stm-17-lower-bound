module

public import STM17.Geometry.Reference
public import Mathlib.GroupTheory.SpecificGroups.Alternating

@[expose] public section

/-!
A coordinate chart for geometric piece poses.  The orientation is an actual
even permutation of four sticker axes, not a byte or a multiplication table.
Parity-dependent XY swaps account for the home and destination corners.
-/

namespace GodsNumber.Geometry

abbrev AxisOrientation := alternatingGroup Axis

/-- Product of the four geometric coordinate signs. -/
def cornerParity (c : Corner) : ℤˣ := ∏ a, if c a then (1 : ℤˣ) else -1

theorem cornerParity_unit_square (c : Corner) : cornerParity c * cornerParity c = 1 :=
  Int.units_mul_self _

theorem signedBool_xor (b e : Bool) :
    (if b ^^ e then (1 : ℤˣ) else -1) =
      (if b then (1 : ℤˣ) else -1) * Frame.flipSign e := by
  cases b <;> cases e <;> simp [Frame.flipSign]

theorem cornerParity_frame (f : Frame) (c : Corner) :
    cornerParity (f.cornerPerm c) = cornerParity c * ∏ a, Frame.flipSign (f.flip a) := by
  unfold cornerParity
  rw [← Equiv.prod_comp f.axes]
  simp only [Frame.cornerPerm_apply, Equiv.symm_apply_apply, signedBool_xor,
    Finset.prod_mul_distrib]

/-- A proper pose has axis parity equal to the home/destination parity change. -/
theorem proper_axes_parity (f : Frame) (hf : f ∈ Frame.proper) (c : Corner) :
    f.axes.sign = cornerParity c * cornerParity (f.cornerPerm c) := by
  have hp : f.axes.sign * (∏ a, Frame.flipSign (f.flip a)) = 1 := hf
  rw [cornerParity_frame]
  have hflip : (∏ a, Frame.flipSign (f.flip a)) = f.axes.sign := by
    have h := congrArg (fun u : ℤˣ => f.axes.sign * u) hp
    simpa only [← mul_assoc, Int.units_mul_self, one_mul, mul_one] using h
  rw [hflip]
  simp [← mul_assoc]

/-- Change the local coordinate gauge by an XY swap at odd corners. -/
def cornerGauge (c : Corner) : Equiv.Perm Axis :=
  if cornerParity c = 1 then 1 else Equiv.swap 0 1

theorem cornerGauge_square (c : Corner) : cornerGauge c * cornerGauge c = 1 := by
  unfold cornerGauge
  split <;> simp

theorem cornerGauge_inv (c : Corner) : (cornerGauge c)⁻¹ = cornerGauge c := by
  exact inv_eq_of_mul_eq_one_left (cornerGauge_square c)

@[simp] theorem cornerGauge_cancel (c : Corner) (p : Equiv.Perm Axis) :
    cornerGauge c * (cornerGauge c * p) = p := by
  rw [← mul_assoc, cornerGauge_square, one_mul]

theorem cornerGauge_sign (c : Corner) : (cornerGauge c).sign = cornerParity c := by
  unfold cornerGauge
  split
  · rename_i h; simp [h]
  · rename_i h
    rcases Int.units_eq_one_or (cornerParity c) with hp | hp
    · exact (h hp).elim
    · simp [hp]

/-- Orientation of a proper pose, in "is replaced by" axis convention. -/
def poseOrientation (home : Corner) (f : Frame) (hf : f ∈ Frame.proper) : AxisOrientation :=
  ⟨cornerGauge home * f.axes⁻¹ * cornerGauge (f.cornerPerm home), by
    rw [Equiv.Perm.mem_alternatingGroup]
    simp only [map_mul, map_inv, cornerGauge_sign, Int.units_inv_eq_self]
    rw [proper_axes_parity f hf home]
    simp [← mul_assoc]⟩

/-- Build the unique rigid pose with these home/destination corners and axes. -/
def frameBetween (home pos : Corner) (axes : Equiv.Perm Axis) : Frame where
  axes := axes
  flip a := home a ^^ pos (axes a)

@[simp] theorem frameBetween_corner (home pos : Corner) (axes : Equiv.Perm Axis) :
    (frameBetween home pos axes).cornerPerm home = pos := by
  funext a
  simp [frameBetween]

theorem frameBetween_determinant (home pos : Corner) (axes : Equiv.Perm Axis) :
    Frame.determinant (frameBetween home pos axes) =
      axes.sign * cornerParity home * cornerParity pos := by
  have h := cornerParity_frame (frameBetween home pos axes) home
  rw [frameBetween_corner] at h
  have hflip : (∏ a, Frame.flipSign ((frameBetween home pos axes).flip a)) =
      cornerParity home * cornerParity pos := by
    have hh := congrArg (fun u : ℤˣ => cornerParity home * u) h
    simpa [← mul_assoc] using hh.symm
  unfold Frame.determinant
  rw [hflip]
  exact mul_assoc _ _ _ |>.symm

/-- Decode an even axis orientation into the corresponding proper geometric pose. -/
def poseFromOrientation (home pos : Corner) (o : AxisOrientation) : Frame :=
  frameBetween home pos (cornerGauge pos * (o.val)⁻¹ * cornerGauge home)

theorem poseFromOrientation_proper (home pos : Corner) (o : AxisOrientation) :
    poseFromOrientation home pos o ∈ Frame.proper := by
  change Frame.determinant (frameBetween _ _ _) = 1
  rw [frameBetween_determinant]
  have ho : o.val.sign = 1 := o.property
  simp only [map_mul, map_inv, cornerGauge_sign, ho, inv_one, mul_one]
  simp [mul_assoc]

theorem frameBetween_self (home : Corner) (f : Frame) :
    frameBetween home (f.cornerPerm home) f.axes = f := by
  apply Frame.ext
  · rfl
  · funext a
    simp [frameBetween]

/-- Encoding and decoding a geometric proper pose returns that same pose. -/
theorem pose_orientation_roundtrip (home : Corner) (f : Frame) (hf : f ∈ Frame.proper) :
    poseFromOrientation home (f.cornerPerm home) (poseOrientation home f hf) = f := by
  unfold poseFromOrientation poseOrientation
  simp only [mul_inv_rev, inv_inv, cornerGauge_inv]
  have haxes : cornerGauge (f.cornerPerm home) *
      (cornerGauge (f.cornerPerm home) * (f.axes * cornerGauge home)) * cornerGauge home = f.axes := by
    simp only [← mul_assoc, cornerGauge_square, one_mul]
    simp only [mul_assoc, cornerGauge_square, mul_one]
  rw [haxes]
  exact frameBetween_self home f

/-- Decoding and encoding coordinates returns the original destination and orientation. -/
theorem orientation_pose_roundtrip (home pos : Corner) (o : AxisOrientation) :
    poseOrientation home (poseFromOrientation home pos o)
      (poseFromOrientation_proper home pos o) = o := by
  apply Subtype.ext
  change cornerGauge home * (cornerGauge pos * o.val⁻¹ * cornerGauge home)⁻¹ *
    cornerGauge ((poseFromOrientation home pos o).cornerPerm home) = o.val
  simp only [poseFromOrientation, frameBetween_corner, mul_inv_rev, cornerGauge_inv, inv_inv]
  simp only [← mul_assoc, cornerGauge_square, one_mul]
  simp only [mul_assoc, cornerGauge_square, mul_one]

/-- A complete table-free chart: proper piece poses are destination × A4. -/
def piecePoseEquiv (home : Corner) : Frame.proper ≃ (Corner × AxisOrientation) where
  toFun f := (f.val.cornerPerm home, poseOrientation home f.val f.property)
  invFun p := ⟨poseFromOrientation home p.1 p.2, poseFromOrientation_proper home p.1 p.2⟩
  left_inv f := Subtype.ext (pose_orientation_roundtrip home f.val f.property)
  right_inv p := by
    apply Prod.ext
    · exact frameBetween_corner _ _ _
    · exact orientation_pose_roundtrip home p.1 p.2

/-- Successive rigid actions compose orientations in the inverse-axis convention. -/
theorem poseOrientation_mul (home : Corner) (f g : Frame)
    (hf : f ∈ Frame.proper) (hg : g ∈ Frame.proper) :
    poseOrientation home (g * f) (Frame.proper.mul_mem hg hf) =
      poseOrientation home f hf * poseOrientation (f.cornerPerm home) g hg := by
  apply Subtype.ext
  change cornerGauge home * (g.axes * f.axes)⁻¹ * cornerGauge ((g * f).cornerPerm home) = _
  have hc : (g * f).cornerPerm home = g.cornerPerm (f.cornerPerm home) :=
    congrArg (fun p : Equiv.Perm Corner => p home) (Frame.cornerHom.map_mul g f)
  rw [hc]
  change _ = (cornerGauge home * f.axes⁻¹ * cornerGauge (f.cornerPerm home)) *
    (cornerGauge (f.cornerPerm home) * g.axes⁻¹ * cornerGauge (g.cornerPerm (f.cornerPerm home)))
  simp only [mul_inv_rev]
  simp only [← mul_assoc]
  simp only [mul_assoc, cornerGauge_square, mul_one]

theorem card_axis_orientations : Fintype.card AxisOrientation = 12 := by
  change Fintype.card (alternatingGroup (Fin 4)) = 12
  rw [card_alternatingGroup]
  decide

/-- The proper rigid frame count follows from the geometric pose chart. -/
theorem card_proper_frames : Nat.card Frame.proper = 192 := by
  rw [Nat.card_congr (piecePoseEquiv referenceCorner), Nat.card_prod,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Frame.card_corners, card_axis_orientations]

/-- The corner-dependent chart factor for any signed geometric relabelling. -/
def gaugeFactor (s : Frame) (c : Corner) : Equiv.Perm Axis :=
  cornerGauge (s.cornerPerm c) * s.axes * cornerGauge c

theorem proper_frame_conjugate (s f : Frame) (hf : f ∈ Frame.proper) :
    s * f * s⁻¹ ∈ Frame.proper := by
  change Frame.detHom (s * f * s⁻¹) = 1
  have h : Frame.detHom f = 1 := hf
  simp [h]

/-- Reframing a piece changes its orientation by a home factor and a position factor.
The two factors may be odd for a reflection, but their combined action is even. -/
theorem poseOrientation_reframe (home : Corner) (s f : Frame) (hf : f ∈ Frame.proper) :
    (poseOrientation (s.cornerPerm home) (s * f * s⁻¹)
      (proper_frame_conjugate s f hf)).val =
    gaugeFactor s home * (poseOrientation home f hf).val *
      (gaugeFactor s (f.cornerPerm home))⁻¹ := by
  have hc : (s * f * s⁻¹).cornerPerm (s.cornerPerm home) =
      s.cornerPerm (f.cornerPerm home) := by
    change Frame.cornerHom (s * f * s⁻¹) (Frame.cornerHom s home) =
      Frame.cornerHom s (Frame.cornerHom f home)
    simp only [map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
      Equiv.symm_apply_apply]
  change cornerGauge (s.cornerPerm home) *
    (s.axes * f.axes * s.axes⁻¹)⁻¹ * cornerGauge ((s * f * s⁻¹).cornerPerm (s.cornerPerm home)) = _
  rw [hc]
  simp only [gaugeFactor, poseOrientation, mul_inv_rev, inv_inv, cornerGauge_inv]
  simp [mul_assoc]

/-- An unsigned axis permutation preserves the geometric corner-parity classes. -/
theorem cornerParity_unsigned (s : Frame) (hs : ∀ a, s.flip a = false) (c : Corner) :
    cornerParity (s.cornerPerm c) = cornerParity c := by
  simp [cornerParity_frame, hs]

/-- For unsigned coordinate permutations the chart factor depends only on home parity. -/
theorem gaugeFactor_same_parity (s : Frame) (hs : ∀ a, s.flip a = false)
    (c d : Corner) (hcd : cornerParity c = cornerParity d) :
    gaugeFactor s c = gaugeFactor s d := by
  simp only [gaugeFactor, cornerGauge, cornerParity_unsigned s hs, hcd]

/-- With an unsigned relabelling, within-tag home identities cannot affect the
new orientation at a fixed destination and old orientation. This is the
single-piece reason the home-parity refinement can replace all identities. -/
theorem reframe_orientation_same_parity (s : Frame) (hs : ∀ a, s.flip a = false)
    (h k : Corner) (f g : Frame) (hf : f ∈ Frame.proper) (hg : g ∈ Frame.proper)
    (hparity : cornerParity h = cornerParity k)
    (hpos : f.cornerPerm h = g.cornerPerm k)
    (horient : poseOrientation h f hf = poseOrientation k g hg) :
    poseOrientation (s.cornerPerm h) (s * f * s⁻¹) (proper_frame_conjugate s f hf) =
      poseOrientation (s.cornerPerm k) (s * g * s⁻¹) (proper_frame_conjugate s g hg) := by
  apply Subtype.ext
  rw [poseOrientation_reframe h s f hf, poseOrientation_reframe k s g hg,
    gaugeFactor_same_parity s hs h k hparity, horient, hpos]

end GodsNumber.Geometry
