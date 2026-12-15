{-# OPTIONS --without-K #-}

open import Interval
module Comparison (J : Interval) (u : Interval.Uniformity J) where

open import HoTT
open import Reference
open import SST J u
open import Triangles J
open import Tetrahedra J

module R (n : ℕ) = Interpretation (interpret n)

-- A single change of coordinates at each grade. We orient the matching
-- comparisons from explicit tuples into m, so that the next family
-- is obtained by literal precomposition. No extra alignment paths
-- between the two interpretations of a classifier are needed.

match₁ : (X : F 0) → X × X ≃ m 0 X
match₁ X = (lift-equiv ×-equiv lift-equiv) then edges (R.read 0 X) then reverse (R.decode 0 X)

e₁ : F 1 ≃ Graph
e₁ = fibres (λ X → pre (match₁ X))

module _ (a : F 1) where
  private
    g : Graph
    g = to e₁ a

    raise : Triangle (fst g) (snd g) ≃ GraphAt.Boundary (R.read 1 a)
    raise = iso
      (λ { (x , y , z , a , b , c) → up x , up y , up z , up a , up b , up c })
      (λ { (up x , up y , up z , up a , up b , up c) → x , y , z , a , b , c })
      (λ _ → refl) (λ _ → refl)

  match₂ : Triangle (fst (to e₁ a)) (snd (to e₁ a)) ≃ m 1 a
  match₂ = raise then reverse (GraphAt.triangle (R.read 1 a)) then reverse (R.decode 1 a)

e₂ : F 2 ≃ Two
e₂ = extend e₁ (λ g → Triangle (fst g) (snd g) → Set) (λ a → pre (match₂ a))

module _ (a : F 2) where
  private
    g₂ : Graph
    g₂ = fst (to e₂ a)

    faces : Triangle (fst g₂) (snd g₂) → Set
    faces = snd (to e₂ a)

  B₃ : Set
  B₃ = Tetrahedron (fst g₂) (snd g₂) faces

  private
    z : S.Y 2
    z = R.read 2 a

    raise₃ : B₃ ≃ Tetrahedron (GraphAt.X (fst z)) (GraphAt.E (fst z)) (Faces.T z)
    raise₃ = iso
      (λ { (x , y , z , w , a , b , c , d , e , f , g , h , i , j) →
        up x , up y , up z , up w ,
        up a , up b , up c , up d , up e , up f ,
        up g , up h , up i , up j })
      (λ { (up x , up y , up z , up w ,
            up a , up b , up c , up d , up e , up f ,
            up g , up h , up i , up j) →
        x , y , z , w , a , b , c , d , e , f , g , h , i , j })
      (λ _ → refl) (λ _ → refl)

  match₃ : B₃ ≃ m 2 a
  match₃ = raise₃ then reverse (Faces.tetrahedron z) then reverse (R.decode 2 a)

e₃ : F 3 ≃ Three
e₃ = extend e₂ (λ { ((X , E) , T) → Tetrahedron X E T → Set }) (λ a → pre (match₃ a))

-- These are paths of the entire pairs, including the new families.
square₁ : (a : F 0) (E : m 0 a → Set) → to e₁ (a , E) ≡ (a , to (pre (match₁ a)) E)
square₁ a E = refl

square₂ : (a : F 1) (T : m 1 a → Set) → to e₂ (a , T) ≡ (to e₁ a , to (pre (match₂ a)) T)
square₂ a T = refl

square₃ : (a : F 2) (G : m 2 a → Set) → to e₃ (a , G) ≡ (to e₂ a , to (pre (match₃ a)) G)
square₃ a G = refl
