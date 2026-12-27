module

public import STM17.Geometry.PieceCoordinates
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! The packed corner convention uses negative X/Y/Z bits and a positive
W bit. Face bytes alternate positive and negative sides in X,Y,Z,W order. -/

namespace GodsNumber.Geometry.CubieEncoding

def cornerFromIndex (i : Fin 16) : Corner := fun a =>
  if a = 3 then i.val.testBit 3 else !(i.val.testBit a.val)

def cornerToIndex (c : Corner) : Fin 16 :=
  ⟨(if c 0 then 0 else 1) + 2 * (if c 1 then 0 else 1) +
    4 * (if c 2 then 0 else 1) + 8 * (if c 3 then 1 else 0), by
    split_ifs <;> norm_num⟩

/-- Exact finite round trips for the reference's four-bit location encoding. -/
def cornerIndexEquiv : Fin 16 ≃ Corner where
  toFun := cornerFromIndex
  invFun := cornerToIndex
  left_inv := by decide
  right_inv := by decide

theorem reference_index_fifteen : cornerFromIndex 15 = referenceCorner := by decide

def faceFromByte (i : Fin 8) : Face :=
  (⟨i.val / 2, by omega⟩, decide (i.val % 2 = 0))

def faceToByte (f : Face) : Fin 8 :=
  ⟨2 * f.1.val + (if f.2 then 0 else 1), by
    split_ifs <;> omega⟩

def faceByteEquiv : Fin 8 ≃ Face where
  toFun := faceFromByte
  invFun := faceToByte
  left_inv := by decide
  right_inv := by decide

def siteFromIndex (i : Fin 64) : StickerSite :=
  (cornerFromIndex ⟨i.val / 4, by omega⟩, ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩)

def siteToIndex (x : StickerSite) : Fin 64 :=
  ⟨4 * (cornerToIndex x.1).val + x.2.val, by
    have hc := (cornerToIndex x.1).isLt
    have ha := x.2.isLt
    omega⟩

def siteIndexEquiv : Fin 64 ≃ StickerSite where
  toFun := siteFromIndex
  invFun := siteToIndex
  left_inv := by decide
  right_inv := by decide

end GodsNumber.Geometry.CubieEncoding
