{-# OPTIONS --without-K #-}

open import Interval
module Triangles (J : Interval) where

open import HoTT
open import Reference
open Interval.Interval J
open import Lines J
open import Stage J
open import Section J

module S (n : ℕ) = Stage (stage n)

-- Arrange for the first coordinate of an equivalence to be a given
-- function, by moving the second coordinate along the supplied path.
over : {A B : Set₁} (P : B → Set₁) (e : A ≃ Σ B P) (f : A → B) →
       ((a : A) → f a ≡ fst (to e a)) → A ≃ Σ B P
over P e f h = (λ a → f a , tr P (inv (h a)) (snd (to e a))) ,
  tr isEquiv (funext (λ a → pair (inv (h a)) refl)) (snd e)

edges : (a : S.Y 0) → S.X 0 a × S.X 0 a ≃ S.N 0 a
edges a = iso (λ { (x , y) → x , (λ _ → ⋆) , y })
              (λ { (x , _ , y) → x , y }) (λ _ → refl) (λ _ → refl)

-- Calculate transport in each vertex slot separately. The domain of
-- an edge family still includes the (unique) empty section.
pair-path : {a b : S.Y 0} (p : a ≡ b) (u v : S.X 0 a) →
            tr (S.N 0) p (to (edges a) (u , v)) ≡
            to (edges b) (tr (S.X 0) p u , tr (S.X 0) p v)
pair-path refl u v = refl

module GraphAt (w : S.Y 1) where
  X : Set₁
  X = S.X 1 w

  E : X × X → Set₁
  E p = El (snd w (to (edges (fst w)) p))

  module Ray (x : X) where
    l : I → S.Y 0
    l = S.γ 1 w x

    p : l ₁ ≡ fst w
    p = S.ε 1 w x

    V : I → Set₁
    V i = S.X 0 (l i)

    Star : Set₁
    Star = Σ X (λ y → E (x , y))

    -- A varying vertex is a vertex with an edge from x. Its first
    -- coordinate is, by construction, transport along p.
    end-vertex : Γ V → X
    end-vertex u = tr (S.X 0) p (u ₁)

    module R = Rule.At (Next.input start w x) (λ _ → ⋆)

    opaque
      unfolding Next.assemble
      reads : (u : Γ V) → end-vertex u ≡ fst (to R.section u)
      reads u = action {l ₁} {fst w} (Next.C.endpoint start w x) (u ₁) ∙ R.reads-end u
        where
        action : {a b : S.Y 0} (q : snd a ≡ snd b) (y : S.X 0 a) →
                 tr (S.X 0) (Next.assemble start {G = snd b} refl q) y ≡
                 tr El (happly q ⋆) y
        action {⋆ , F} {⋆ , .F} refl y = refl

    vertex : Γ V ≃ Star
    vertex = over (λ y → E (x , y)) R.section end-vertex reads

    pair-line : Γ V → Γ V → Γ (λ i → S.N 0 (l i))
    pair-line u v i = to (edges (l i)) (u i , v i)

    Edge : Γ V → Γ V → Set₁
    Edge u v = El (snd w (tr (S.N 0) p (pair-line u v ₁)))

    move-edge : (u v : Γ V) → Edge u v ≃ E (end-vertex u , end-vertex v)
    move-edge u v = move (λ b → El (snd w b)) (pair-path p (u ₁) (v ₁))

    Fan : Set₁
    Fan = Σ Star (λ a → Σ Star (λ b → E (fst a , fst b)))

    unpack : S.Face.Tail 1 w x ≃ Σ (Γ V) (λ u → Σ (Γ V) (Edge u))
    unpack = iso
      (λ { (s , y) → (λ i → fst (s i)) , (λ i → snd (snd (s i))) , y })
      (λ { (u , v , y) → pair-line u v , y })
      (λ _ → refl) (λ _ → refl)

    fan : S.Face.Tail 1 w x ≃ Fan
    fan = unpack then
      extend vertex (λ a → Σ Star (λ b → E (fst a , fst b))) (λ u →
      extend vertex (λ b → E (end-vertex u , fst b)) (move-edge u))

  Boundary : Set₁
  Boundary = Triangle X E

  opaque
    triangle : S.N 1 w ≃ Boundary
    triangle = fibres Ray.fan then
      iso (λ { (x , (y , a) , (z , b) , c) → x , y , z , a , b , c })
          (λ { (x , y , z , a , b , c) → x , (y , a) , (z , b) , c })
          (λ _ → refl) (λ _ → refl)
