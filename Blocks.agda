{-# OPTIONS --without-K #-}

open import Interval
module Blocks (J : Interval) where

open import HoTT
open import Reference
open Interval.Interval J
open import Lines J

-- Turn a section of pairs into two columns of a table.
columns : {P : I → Set₁} {Q : (i : I) → P i → Set₁} →
          Γ (λ i → Σ (P i) (Q i)) ≃ Σ (Γ P) (λ s → Γ (λ i → Q i (s i)))
columns {P} {Q} = split P Q

-- Pure rearrangement of finite telescopes. A star is one vertex
-- together with its edge from the apex. A panel joins two stars by
-- an edge and a triangle. The three panels use the SAME three stars.
module Around (X : Set₁) (E : X × X → Set₁) (T : Triangle X E → Set₁) (x : X) where
  Star : Set₁
  Star = Σ X (λ y → E (x , y))

  Panel : Star → Star → Set₁
  Panel (y , a) (z , b) = Σ (E (y , z)) (λ d → T (x , y , z , a , b , d))

  Sides : Set₁
  Sides = Σ Star λ a → Σ Star λ b → Σ Star λ c → Panel a b × Panel a c × Panel b c

  opposite : Sides → Triangle X E
  opposite ((y , a) , (z , b) , (w , c) , (d , g) , (e , h) , (f , k)) = y , z , w , d , e , f

  module Read (V : I → Set₁) (U : (i : I) → V i × V i → Set₁)
              (one : Γ V ≃ Star)
              (two : (u v : Γ V) → Γ (λ i → U i (u i , v i)) ≃ Panel (to one u) (to one v)) where
    Edges : Γ V → Γ V → Set₁
    Edges u v = Γ (λ i → U i (u i , v i))

    Fields : Set₁
    Fields = Σ (Γ V) λ u → Σ (Γ V) λ v → Σ (Γ V) λ w → Edges u v × Edges u w × Edges v w

    split-fields : Γ (λ i → Triangle (V i) (U i)) ≃ Fields
    split-fields =
      columns then fibres (λ _ →
      columns then fibres (λ _ →
      columns then fibres (λ _ →
      columns then fibres (λ _ → columns))))

    blocks : Γ (λ i → Triangle (V i) (U i)) ≃ Sides
    blocks = split-fields then
      extend one (λ a → Σ Star λ b → Σ Star λ c → Panel a b × Panel a c × Panel b c) (λ u →
      extend one (λ b → Σ Star λ c → Panel (to one u) b × Panel (to one u) c × Panel b c) (λ v →
      extend one (λ c → Panel (to one u) (to one v) × Panel (to one u) c × Panel (to one v) c)
        (λ w → two u v ×-equiv two u w ×-equiv two v w)))

order : (X : Set₁) (E : X × X → Set₁) (T : Triangle X E → Set₁) →
        Σ X (λ x → Σ (Around.Sides X E T x) (λ s → T (Around.opposite X E T x s))) ≃
        Tetrahedron X E T
order X E T = iso
  (λ { (x , ((y , a) , (z , b) , (w , c) , (d , g) , (e , h) , (f , k)) , l) →
    x , y , z , w , a , b , c , d , e , f , g , h , k , l })
  (λ { (x , y , z , w , a , b , c , d , e , f , g , h , k , l) →
    x , ((y , a) , (z , b) , (w , c) , (d , g) , (e , h) , (f , k)) , l })
  (λ _ → refl) (λ _ → refl)
