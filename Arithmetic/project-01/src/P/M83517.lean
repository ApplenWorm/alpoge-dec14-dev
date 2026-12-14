import P.M83250
import P.M85115
import P.M85219
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Matrix w249175.P.w078161 in
open w357067.w664428 (w632472 w391106) in
theorem w249175.P.w090126 (w074208 : w249175.w974965) (w124499 : w249175.w778952) : w249175.w255795 := by
  intro K _ A m c e
  obtain ⟨y, hy⟩ := (w074208 K A m c).1
  obtain ⟨Ω₀, j₀, t₀⟩ := w357067.w664428.w556319 (g := A.dim) (w691979 A) e rfl
  obtain ⟨U, t, u, N₀, x, -⟩ := t₀.exp
  let mem : w632472 (w691979 A) e → Fin m → Prop := fun P j => ⊤ ≤ P.v207258 ⁻¹ᵁ c.U j
  let val : w632472 (w691979 A) e → Fin m → Fin m → ℂ := fun P j i => v790910.ev P.v207258 (c.U j) (c.s j i)
  have h0 : ∀ P, ∃ j, mem P j := fun P => w511153 P.v207258 c.U c.cover
  have h1 : ∀ P j, mem P j → val P j j = 1 := fun P j p => (congrArg (v790910.ev P.v207258 (c.U j)) (c.self j)).trans (w501216 P.v207258 _ p)
  have h2 : ∀ P j i, mem P j → val P j i ≠ 0 → mem P i := fun P j i p n => w206100 P.v207258 p (c.s j i) n (c.inf i j)
  have h3 : ∀ P i j k, mem P i → mem P j → val P j k = val P j i * val P i k := fun P i j k p q =>
    c.mul ℂ (e.comp (algebraMap K Q)) P i j k p q
  have h4 : ∀ P P' j, mem P j → mem P' j → (∀ i, val P j i = val P' j i) → P = P' := fun P P' j p q h =>
    c.inj ℂ (e.comp (algebraMap K Q)) P P' j p q h
  obtain ⟨Ω, N, n, j, Λ, H, ϑ, sg, dt, n0, hj, w456038, w475049, hΛ, lt, pr, w589363, t1, t2, w823203, w748634⟩ :=
    tor w124499 u (v790910.w413205 K (w691979 A) U t _ u x) mem val h0 h1 h2 h3 h4 fun j i => x.w499379 (c.U j) (c.s j i)
  let ι : w207321 A →+ w632472 (w691979 A) e := v790910.w300491.map (w691979 A) e rfl
  obtain ⟨G, hG⟩ := w279251 u N ι
  refine ⟨y, Ω, j, Λ, G, hy, ⟨rfl, sg, ⟨w456038, n, n0, w475049⟩, U, t, u, N, x, dt, hj⟩, ⟨fun a => ?_, fun a P => ?_⟩,
    ⟨lt, pr, fun a => ?_, ⟨fun z => ?_, fun a h => ?_⟩, fun z n n0 h => ?_⟩, H, ϑ, w589363, t1, t2, fun z P h => ?_, w823203, fun z κ η h => ?_⟩
  · rw [hΛ, hj]
  · rw [hG, hj]
  · obtain ⟨w, hw⟩ := x.surj (ι a)
    obtain ⟨z, rfl⟩ := w020667 dt w
    exact ⟨z, (hG z a).2 hw⟩
  · rw [hG, hΛ, map_zero]
  · rw [hG, mulVec_zero, map_zero] at h
    exact v790910.w350878 (w691979 A) e rfl (h.symm.trans (map_zero ι).symm)
  · obtain ⟨P, hP⟩ := v467982 (u (N *ᵥ z)) fun σ k => w357067.w664428.w866251 k (w307534 u N n0 ((hΛ _).1 h))
    exact ⟨P, (hG z P).2 hP.symm⟩
  · obtain ⟨i, p, q⟩ := hy P
    obtain ⟨p1, p2⟩ := w053718 (w691979 A) e rfl P (U := c.U i) p
    have h5 := w748634 z i
    rw [(hG z P).1 h] at h5
    obtain ⟨κ, -, r⟩ := h5 p1
    refine ⟨κ, r.trans (congrArg (κ • ·) (funext fun l => ?_))⟩
    exact (p2 (c.s i l)).trans (congrArg e (congrFun q l).symm)
  · obtain ⟨i, p⟩ := h0 (u (N *ᵥ z))
    obtain ⟨a, ha, r⟩ := w748634 z i p
    obtain ⟨P, hP⟩ := v467982 (u (N *ᵥ z)) fun σ k => by
      have q : mem (w391106 (w691979 A) (fun z _ => k z) (u (N *ᵥ z))) i ∧ ∀ s, v790910.ev (w391106 (w691979 A) (fun z _ => k z) (u (N *ᵥ z))).v207258 (c.U i) s =
          (σ : ℂ →+* ℂ) (v790910.ev (u (N *ᵥ z)).v207258 (c.U i) s) := w053718 (w691979 A) (σ : ℂ →+* ℂ) _ (u (N *ᵥ z)) (U := c.U i) p
      exact h4 _ _ i q.1 p fun l => (q.2 (c.s i l)).trans (v062926 e (σ : ℂ →+* ℂ) k ha (h1 _ i p) (r.symm.trans h) l)
    exact ⟨P, (hG z P).2 hP.symm⟩
