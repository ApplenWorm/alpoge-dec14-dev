module
public import P.M01369
public import P.M12445
public import P.M37002
import P.M28838
import P.M97251
import P.M81500
import P.M73552

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {hT : w177396} {s : w119141} {d : ℕ}

structure w130153.w487496 {F K κ : Type} [Field F] [Field K] [Algebra F K] [Fintype κ] {N : ℕ}
    (t : w130153 κ N F) (η : Frame F K) (u : κ → K) : Prop where
  eqn : ∀ c, t.χ c = η.v167555 (u c)
  trace : ∀ γ, t.τ γ = η.w021049 (∏ c, u c ^ (γ c : ℕ))

theorem w084521.w456874 {Ω φ : Type} (V : w084521 hT s d Ω) {b : w201712 s V.v276569}
    (hb : ∀ o, (V.C o).w200862 (V.f o) (b.w560990 (V.v080867 o))) (sc : φ → w852238 s.σ.g → V.v276569) :
    ∃ t : w950109 s φ V.v276569, t.scale = sc ∧
      (∀ o (c : w405116 s φ), (t.w560990 (V.v080867 o)).w776169 c (b.w560990 (V.v080867 o))) ∧
      ∀ o f η, ((t.w560990 (V.v080867 o)).table f η).w487496 ((V.C o).v761929 η)
        fun c => V.v080867 o (sc f c) • (V.C o).w116414 (V.f o) η c := by
  have w532205 : b.w776169 :=
    w201712.w776169.w164136 w314732.w364123 fun o => (hb o).w380616
  have hn : 0 < s.σ.w095456 := by have := s.σ.w234588; omega
  have key := fun (f : φ) (η : s.w114624) =>
    w703207 (F := fun o => (V.X o).F) (K := fun o => (V.X o).K) (J := V.J)
      (x := fun o => (V.C o).w940468 (s.w702092 η)) (y := fun o => (V.C o).w225255 (s.w702092 η))
      (η := fun o => (V.C o).v761929 η) (D := (8 * s.σ.w095456 + 2) * s.w682452) s.w252263 hn
      (s.w640541 η) (w201712.w322866 w532205.branch (sc f) η)
      (fun o => by rw [← w201712.w797512]; exact (hb o).w342427 _ η)
      (fun o => by rw [← w201712.w797512]; exact (hb o).v137001 _ η)
      (fun o => by rw [← w201712.w797512]; exact ((hb o).w201723 _ η).symm)
      (fun o c => by
        rw [← w201712.w797512, (hb o).w164313]
        exact ((V.C o).w214601 (fun i => (V.bounded i).mem o) η c).smul _)
  choose tb w802162 using key
  refine ⟨⟨sc, tb⟩, rfl, fun o c f η _ => ?_, fun o f η => ⟨fun c => ?_, fun γ => ?_⟩⟩
  · change ((tb f η).w560990 (V.v080867 o)).w009652
      ((b.w560990 (V.v080867 o)).v761929 (fun i => V.v080867 o (sc f i)) η) _ _
    rw [w201712.w797512]
    exact (w802162 f η o).1
  · change ((tb f η).w560990 (V.v080867 o)).χ c = _
    rw [(w802162 f η o).2.1 c, ← w201712.w797512, (hb o).w164313]
  · change ((tb f η).w560990 (V.v080867 o)).τ γ = _
    rw [(w802162 f η o).2.2 γ, ← w201712.w797512]
    simp only [(hb o).w164313]

variable {F K κ : Type} [Field F] [NumberField F] [Field K] [Algebra F K] [Fintype κ] {N : ℕ} {t : w130153 κ N F}
  {η : Frame F K} {u : κ → K}

theorem w130153.w487496.v815630 (h : t.w487496 η u) {l : HeightOneSpectrum (𝓞 F)}
    (hu : ∀ c, u c ∈ η.v942309 l) : ∀ z ∈ t.v716576, FinitePlace.mk l z ≤ 1 := by
  rintro z (hz | hz)
  · obtain ⟨c, w842588, rfl⟩ := Set.mem_iUnion.1 hz
    rw [h.eqn c]
    exact (w564607 l _).2 (Frame.w896921 (hu c) w842588.2 w842588.1)
  · obtain ⟨γ, i, rfl⟩ := Set.mem_iUnion.1 hz
    rw [h.trace γ]
    exact (w564607 l _).2
      (Frame.w852257 (prod_mem fun c _ => pow_mem (hu c) _) i)

theorem w130153.w487496.w214607 (h : t.w487496 η u) {v : InfinitePlace F} {B D n : ℕ}
    (hD : ∀ c, η.v702672 D (u c)) (hn : η.v838020 ≤ n) (hB : n * D ≤ B) (hB' : Fintype.card κ * N * D ≤ B) {M : ℝ}
    (hM : 1 ≤ M) (hu : ∀ c, η.v232916 v B (u c) ≤ M) :
    ∀ z ∈ t.v716576, v z ≤ w283597 B * 2 ^ n * M ^ (n + Fintype.card κ * N) := by
  have hC : (0 : ℝ) ≤ w283597 B := zero_le_one.trans (w571123 B)
  rintro z (hz | hz)
  · obtain ⟨c, w842588, rfl⟩ := Set.mem_iUnion.1 hz
    rw [h.eqn c]
    refine ((hD c).w525011 ((Nat.mul_le_mul_right D hn).trans hB) w842588.1 w842588.2).trans ?_
    have h1 : max 1 (η.v232916 v B (u c)) ≤ M := max_le hM (hu c)
    have h2 : max 1 (η.v232916 v B (u c)) ^ η.v838020 ≤ M ^ (n + Fintype.card κ * N) :=
      (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) h1 _).trans (pow_le_pow_right₀ hM (by omega))
    have h3 : (2 : ℝ) ^ η.v838020 ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hn
    gcongr
  · obtain ⟨γ, i, rfl⟩ := Set.mem_iUnion.1 hz
    rw [h.trace γ]
    have hsum : ∑ c, (γ c : ℕ) ≤ Fintype.card κ * N := by
      calc ∑ c, (γ c : ℕ) ≤ ∑ _c : κ, N := Finset.sum_le_sum fun c _ => (γ c).isLt.le
        _ = Fintype.card κ * N := by simp
    have hb : η.v702672 B (∏ c, u c ^ (γ c : ℕ)) :=
      (Frame.w435129 hD _).mono ((Nat.mul_le_mul_right D hsum).trans hB')
    have hs : η.v232916 v B (∏ c, u c ^ (γ c : ℕ)) ≤ M ^ (n + Fintype.card κ * N) := by
      refine (Frame.w135113 _ _).trans ?_
      simp only [Frame.w459205]
      calc ∏ c, η.v232916 v B (u c) ^ (γ c : ℕ) ≤ ∏ c, M ^ (γ c : ℕ) := by
            gcongr
            all_goals first | exact hu _ | exact Frame.v468008 (η := η) (v := v) (B := B) _ |
              exact fun c _ => pow_nonneg (Frame.v468008 (η := η) (v := v) (B := B) _) _
        _ = M ^ (∑ c, (γ c : ℕ)) := Finset.prod_pow_eq_pow_sum _ _ _
        _ ≤ M ^ (n + Fintype.card κ * N) := pow_le_pow_right₀ hM (by omega)
    have w795580 : (η.v838020 : ℝ) ≤ 2 ^ n := by exact_mod_cast hn.trans Nat.lt_two_pow_self.le
    refine (hb.w519565 i).trans ?_
    gcongr
    exact Frame.v468008 _

end w439130.w250134
