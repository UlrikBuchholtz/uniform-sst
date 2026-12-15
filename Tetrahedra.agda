{-# OPTIONS --without-K #-}

open import Interval
module Tetrahedra (J : Interval) where

open import HoTT
open import Reference
open Interval.Interval J
open import Lines J
open import Stage J
open import Section J
open import Triangles J
open import Blocks J

-- Transport a triangle one slot at a time, using a given path p of
-- vertex classifiers and a family path q above p. The adjustment at
-- each edge is the very same pair-path as in the triangle comparison.
module End {a b : S.Y 0} (F : S.N 0 a → 𝒞) (G : S.N 0 b → 𝒞)
           (p : a ≡ b) (q : F ≡ (λ t → G (tr (S.N 0) p t))) where
  edge : (u v : S.X 0 a) → GraphAt.E (a , F) (u , v) →
         GraphAt.E (b , G) (tr (S.X 0) p u , tr (S.X 0) p v)
  edge u v d = tr (λ t → El (G t)) (pair-path p u v) (tr El (happly q (to (edges a) (u , v))) d)

  slots : GraphAt.Boundary (a , F) → GraphAt.Boundary (b , G)
  slots (u , v , w , d , e , f) =
    tr (S.X 0) p u , tr (S.X 0) p v , tr (S.X 0) p w ,
    edge u v d , edge u w e , edge v w f

-- Naturality of the inverse comparison. Eliminate both paths with
-- their targets free. There is no uniqueness assumption on labels.
opaque
  unfolding Next.assemble
  commute : (c : (w : S.Y 1) → GraphAt.Boundary w → S.N 1 w) →
            {a b : S.Y 0} (F : S.N 0 a → 𝒞) (G : S.N 0 b → 𝒞)
            (p : a ≡ b) (q : F ≡ (λ t → G (tr (S.N 0) p t))) (r : GraphAt.Boundary (a , F)) →
            tr (S.N 1) (Next.assemble (stage 1) {G = G} p q) (c (a , F) r)
            ≡ c (b , G) (End.slots F G p q r)
  commute c F .F refl refl r = refl

module Faces (z : S.Y 2) where
  w : S.Y 1
  w = fst z

  open GraphAt (fst z)

  T : Boundary → Set₁
  T r = El (snd z (from triangle r))

  module At (x : X) where
    open Ray x
    open Around X E T x hiding (Star)

    line : I → S.Y 1
    line = S.γ 2 z x

    U : (i : I) → V i × V i → Set₁
    U i = GraphAt.E (line i)

    -- For a pair of varying vertices use the edge section rule.
    -- Its cone is a triangle whose boundary must be the one selected
    -- by the inverse of GraphAt.triangle, including the third edge.
    module Pair (u v : Γ V) where
      module R₂ = Rule.At (Next.input (stage 1) z x) (pair-line u v)

      argument : Edge u v → S.N 1 w
      argument y = x , pair-line u v , y

      label : Edge u v → Set₁
      label y = El (snd z (argument y))

      first-edge : R₂.Sections → Edge u v
      first-edge t = tr El (happly (Next.C.endpoint (stage 1) z x) (pair-line u v ₁)) (t ₁)

      face : E (end-vertex u , end-vertex v) → Boundary
      face d = x , end-vertex u , end-vertex v , snd (to vertex u) , snd (to vertex v) , d

      -- All three edges of this face are read by exactly the map
      -- used in triangle. Only its inverse law remains to be applied.
      opaque
        unfolding GraphAt.triangle
        selected : (y : Edge u v) → face (to (move-edge u v) y) ≡ to triangle (argument y)
        selected y = refl

      correct : (y : Edge u v) → label y ≃ T (face (to (move-edge u v) y))
      correct y = move (λ b → El (snd z b))
        (inv (ret triangle (argument y)) ∙ ap (from triangle) (inv (selected y)))

      panel : R₂.Sections ≃ Panel (to vertex u) (to vertex v)
      panel = over label R₂.section first-edge R₂.reads-end then
        extend (move-edge u v) (λ d → T (face d)) correct

    module B = Read V U vertex Pair.panel

    q : snd (line ₁) ≡ (λ t → snd w (tr (S.N 0) p t))
    q = Next.C.endpoint (stage 1) z x

    opaque
      blocks : Γ (λ i → GraphAt.Boundary (line i)) ≃ Sides
      blocks = B.blocks

      slots-agree : (r : Γ (λ i → GraphAt.Boundary (line i))) →
        End.slots (snd (line ₁)) (snd w) p q (r ₁) ≡ opposite (to blocks r)
      slots-agree r = refl

    end-path : (c : (a : S.Y 1) → GraphAt.Boundary a → S.N 1 a)
               (r : Γ (λ i → GraphAt.Boundary (line i))) →
      tr (S.N 1) (S.ε 2 z x) (c (line ₁) (r ₁)) ≡ c w (opposite (to blocks r))
    end-path c r =
      commute c {S.γ 1 (fst z) x ₁} {fst (fst z)}
        (Next.C.A (stage 1) z x ₁) (snd (fst z))
        (S.ε 1 (fst z) x) (Next.C.endpoint (stage 1) z x) (r ₁) ∙
      ap (c w) (slots-agree r)

    -- Intermediate coordinates: take sections of the explicit
    -- triangle telescope, then attach the label on the opposite face.
    Tuple : Set₁
    Tuple = Σ (Γ (λ i → GraphAt.Boundary (line i))) (λ r → T (opposite (to blocks r)))

    raw : Tuple ≃ S.Face.Tail 2 z x
    raw = extend (Π-equiv (λ i → reverse (GraphAt.triangle (line i))))
      (λ s → El (S.Face.E 2 z x (s ₁)))
      (λ r → move (λ b → El (snd z b))
        (inv (end-path (λ a → from (GraphAt.triangle a)) r)))

    sides : Tuple ≃ Σ Sides (λ r → T (opposite r))
    sides = reindex blocks (λ r → T (opposite r))

  tetrahedron : S.N 2 z ≃ Tetrahedron X E T
  tetrahedron = reverse (fibres At.raw) then fibres At.sides then order X E T
