{-# OPTIONS --without-K #-}

open import Interval
module Faces (J : Interval) where

open import HoTT
open Interval.Interval J
open import Lines J
open import Stage J
open import Simplex J

-- Positions in a simplex with n vertices.
data Fin : ℕ → Set where
  first : {n : ℕ} → Fin (suc n)
  next  : {n : ℕ} → Fin n → Fin (suc n)

-- Include the old positions when one more is appended on the right.
raise : {n : ℕ} → Fin n → Fin (suc n)
raise first = first
raise (next i) = next (raise i)

infix 2 _≤_
data _≤_ : {n : ℕ} → Fin n → Fin n → Set where
  least : {n : ℕ} {j : Fin (suc n)} → first ≤ j
  both  : {n : ℕ} {i j : Fin n} → i ≤ j → next i ≤ next j

-- Delete the first vertex by reading the ordinary part of the tail.
-- Otherwise retain it and delete pointwise in the remaining section.
opaque
  delete : (n : ℕ) → Fin (suc (suc n)) → (w : S.Y (suc n)) →
           Whole (suc n) w → Whole n (fst w)
  delete n first w (x , s) = tr (Whole n) (S.ε (suc n) w x) (s ₁)
  delete zero (next i) w (x , s) = x
  delete (suc n) (next i) w (x , s) = x , (λ j → delete n i (S.γ (suc (suc n)) w x j) (s j))

-- Any operation on the tail commutes with the actual endpoint
-- conversions, since the upper conversion is assembled over the lower.
private
  opaque
    unfolding Next.assemble
    natural : (n : ℕ) (f : (w : S.Y (suc n)) → Whole (suc n) w → Whole n (fst w))
              {a b : S.Y n} {F : S.N n a → 𝒞} {G : S.N n b → 𝒞}
              (p : a ≡ b) (q : F ≡ (λ r → G (tr (S.N n) p r)))
              (s : Whole (suc n) (a , F)) →
              tr (Whole n) p (f (a , F) s) ≡
              f (b , G) (tr (Whole (suc n)) (Next.assemble (stage (suc n)) {G = G} p q) s)
    natural n f refl refl s = refl

-- dᵢ dⱼ₊₁ = dⱼ dᵢ for i ≤ j, including the adjacent case i = j.
opaque
  unfolding delete
  delete-law : (n : ℕ) {i j : Fin (suc (suc n))} → i ≤ j →
               (w : S.Y (suc (suc n))) (a : Whole (suc (suc n)) w) →
               delete n i (fst w) (delete (suc n) (next j) w a) ≡
               delete n j (fst w) (delete (suc n) (raise i) w a)
  delete-law n {j = j} least w (x , s) =
    natural n (delete n j) {G = snd (fst w)}
      (S.ε (suc n) (fst w) x) (Next.C.endpoint (stage (suc n)) w x) (s ₁)
  delete-law zero (both h) w (x , s) = refl
  delete-law (suc n) (both h) w (x , s) =
    ap (λ t → x , t) (funext (λ k → delete-law n h (S.γ (suc (suc (suc n))) w x k) (s k)))

-- Cancel a change of coordinates in the middle of a commuting square.
private
  cancel-middle : {A : Set} {B C : Set₁} (e : A ≃ B) (f g : B → C) (x y : B) →
                  f x ≡ g y → f (to e (from e x)) ≡ g (to e (from e y))
  cancel-middle e f g x y p = ap f (sec e x) ∙ p ∙ inv (ap g (sec e y))

module SmallFaces (u : Uniformity) where
  open import SST J u
  open SmallSimplices u

  face : (n : ℕ) → Fin (suc (suc n)) → (w : F (suc n)) →
         Simplex (suc n) w → Simplex n (drop n w)
  face n i w a = from (present n (fst w))
    (delete n i (R.read (suc n) w) (to (present (suc n) w) a))

  face-law : (n : ℕ) {i j : Fin (suc (suc n))} → i ≤ j →
             (w : F (suc (suc n))) (a : Simplex (suc (suc n)) w) →
             face n i (fst w) (face (suc n) (next j) w a) ≡
             face n j (fst w) (face (suc n) (raise i) w a)
  face-law n {i} {j} h w a =
    ap (from (present n (fst (fst w))))
      (cancel-middle (present (suc n) (fst w))
        (delete n i (fst z)) (delete n j (fst z))
        (delete (suc n) (next j) z t) (delete (suc n) (raise i) z t)
        (delete-law n h z t))
    where
    z : S.Y (suc (suc n))
    z = R.read (suc (suc n)) w

    t : Whole (suc (suc n)) z
    t = to (present (suc (suc n)) w) a
