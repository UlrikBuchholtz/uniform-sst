{-# OPTIONS --without-K #-}

module Reference where

open import HoTT

-- Ordinary finite telescopes. These expressions do not mention a line
-- or a universe of local types. The positions are ordered, even when
-- two of their labels happen to coincide.
module _ {ℓ : Level} (X : Set ℓ) (E : X × X → Set ℓ) where
  Triangle : Set ℓ
  Triangle = Σ X λ x → Σ X λ y → Σ X λ z → E (x , y) × E (x , z) × E (y , z)

  Tetrahedron : (Triangle → Set ℓ) → Set ℓ
  Tetrahedron T =
    Σ X λ x → Σ X λ y → Σ X λ z → Σ X λ w →
    Σ (E (x , y)) λ a → Σ (E (x , z)) λ b → Σ (E (x , w)) λ c →
    Σ (E (y , z)) λ d → Σ (E (y , w)) λ e → Σ (E (z , w)) λ f →
    T (x , y , z , a , b , d) ×
    T (x , y , w , a , c , e) ×
    T (x , z , w , b , c , f) ×
    T (y , z , w , d , e , f)

Graph : Set₁
Graph = Σ Set (λ X → X × X → Set)

Two : Set₁
Two = Σ Graph (λ g → Triangle (fst g) (snd g) → Set)

Three : Set₁
Three = Σ Two (λ { ((X , E) , T) → Tetrahedron X E T → Set })
