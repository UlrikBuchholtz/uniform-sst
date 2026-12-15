{-# OPTIONS --without-K #-}

open import Interval
module Simplex (J : Interval) where

open import HoTT
open Interval.Interval J
open import Lines J
open import Stage J
open import Section J

-- Two descriptions of a filled simplex, at variable dimension.
-- Count by dimension, so Whole 0 is the vertex type.
module S (n : ℕ) = Stage (stage n)

Whole : (n : ℕ) → S.Y n → Set₁
Whole zero w = S.X 0 w
Whole (suc n) w = Σ (S.X (suc n) w) (λ x → Γ (λ i → Whole n (S.γ (suc n) w x i)))

module _ (R : Stage) where
  open Stage R

  Total : Y → Set₁
  Total w = Σ (M (fst w)) (λ b → El (snd w b))

module Successor (R : Stage) where
  open Stage R
  open Next R
  module T = Stage step

  -- On the line at x, split each simplex into boundary and label.
  -- Keep the entire boundary section s fixed while applying the rule.
  module At (z : T.Y) (x : T.X z) where
    open Face (fst z) x
    module L (s : Γ B) = Rule.At (input z x) s

    pieces : Γ (λ i → Total R (T.γ z x i)) ≃ Σ (Γ B) L.Pairs
    pieces = split B (λ i b → El (C.A z x i b)) then fibres L.section

  assemble-total : (z : T.Y) →
    Σ (T.X z) (λ x → Γ (λ i → Total R (T.γ z x i))) ≃ Total step z
  assemble-total z = fibres (At.pieces z) then
    iso (λ { (x , s , y , g) → (x , s , y) , g })
        (λ { ((x , s , y) , g) → x , s , y , g })
        (λ _ → refl) (λ _ → refl)

whole-total : (n : ℕ) (w : S.Y n) → Whole n w ≃ Total (stage n) w
whole-total zero w = iso (λ x → ⋆ , x) snd (λ _ → refl) (λ _ → refl)
whole-total (suc n) w =
  fibres (λ x → Π-equiv (λ i → whole-total n (S.γ (suc n) w x i))) then
  Successor.assemble-total (stage n) w

module SmallSimplices (u : Uniformity) where
  open import SST J u
  module R (n : ℕ) = Interpretation (interpret n)

  -- The usual small type of a boundary equipped with its filler.
  Simplex : (n : ℕ) → F n → Set
  Simplex zero X = X
  Simplex (suc n) (a , G) = Σ (m n a) G

  private
    change : {T : Set} {B : Set₁} (e : T ≃ B) (G : T → Set) →
             Σ T G ≃ Σ B (λ b → Lift (G (from e b)))
    change e G = extend e (λ b → Lift (G (from e b))) (λ t → move G (inv (ret e t)) then lift-equiv)

    actual : (n : ℕ) (a : F n) → Simplex n a ≃ Total (stage n) (R.read n a)
    actual zero X = lift-equiv then whole-total 0 (R.read 0 X)
    actual (suc n) (a , G) = change (R.decode n a) G

  opaque
    present : (n : ℕ) (a : F n) → Simplex n a ≃ Whole n (R.read n a)
    present n a = actual n a then reverse (whole-total n (R.read n a))
