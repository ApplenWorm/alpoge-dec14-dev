module
public import P.M46938
public import P.M24412
public import P.M05842
public import P.M95083

@[expose] public section

noncomputable section
namespace w387988.w898504.w193132
open Finset Real NumberField IsDedekindDomain w944816 w735119
open scoped Classical

section Laws
variable {Ω α β γ : Type}

private lemma w089765 (μ : w403676 Ω) (X : Ω → α) (f : α → β) (hf : Function.Injective f) :
    μ.w536605 (fun ω => f (X ω)) = μ.w536605 X := by
  unfold w403676.w536605
  rw [show μ.supp.image (fun ω => f (X ω)) = (μ.supp.image X).image f by rw [Finset.image_image]; rfl,
    Finset.sum_image fun x _ y _ h => hf h]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [w403676.w987722, hf.eq_iff]

private lemma w053731 (μ : w403676 Ω) (X : Ω → α) (Z : Ω → γ) (Y : Ω → β) :
    μ.w974530 (fun ω => (Z ω, X ω)) Y = μ.w974530 (fun ω => (X ω, Z ω)) Y := by
  unfold w403676.w974530
  congr 1
  have h := w089765 μ (fun ω => ((X ω, Z ω), Y ω)) (fun p => ((p.1.2, p.1.1), p.2))
    (fun p p' h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Prod.ext h.1.2 h.1.1) h.2)
  exact h

private lemma w664001 (hE : w003576) (μ : w403676 Ω) (hμ : μ.w249543) (X : Ω → α) (Y : Ω → γ)
    (W : Ω → β) (h : μ.w321621 (fun ω => (W ω, Y ω)) X) : μ.w974530 X W ≤ μ.w974530 Y W := by
  have h1 := (hE μ Y W X hμ).2.2.2.2.2
  have h2 := (hE μ X W Y hμ).2.2.2.2.2
  have h3 := (hE μ X (fun ω => (W ω, Y ω)) X hμ).2.2.2.2.1 h
  have h4 := (hE μ Y (fun ω => (W ω, X ω)) X hμ).1
  have h5 := w053731 μ X Y W
  linarith

private lemma w885316 (hE : w003576) (μ : w403676 Ω) (hμ : μ.w249543) {δ : Type} (X : Ω → α) (Y : Ω → β)
    (Y' : Ω → δ) (Z : Ω → γ) (w512847 : μ.w321621 (fun ω => (Y ω, X ω)) Z)
    (hY : μ.w321621 (fun ω => (Y ω, Z ω)) Y') : μ.w974530 X Y - μ.w974530 X Y' ≤ μ.w974530 Z Y := by
  have h1 := (hE μ Z Y X hμ).2.2.2.2.2
  have h2 := (hE μ X Y Z hμ).2.2.2.2.2
  have h3 := (hE μ Z (fun ω => (Y ω, X ω)) Z hμ).2.2.2.2.1 w512847
  have h4 := (hE μ X Y' (fun ω => (Y ω, Z ω)) hμ).2.2.2.1 hY
  have h5 := w053731 μ X Z Y
  linarith

private lemma w083274 (hE : w003576) (μ : w403676 Ω) (hμ : μ.w249543) {δ : Type} (X : Ω → α) (Y : Ω → β)
    (Y' : Ω → δ) (Z : Ω → γ) (hY : μ.w321621 Y' (fun ω => (Y ω, Z ω))) :
    μ.w974530 Z Y - μ.w974530 Z (fun ω => (Y ω, X ω)) ≤ μ.w974530 X Y - μ.w974530 X Y' := by
  have h1 := (hE μ Z Y X hμ).2.2.2.2.2
  have h2 := (hE μ X Y Z hμ).2.2.2.2.2
  have h4 := (hE μ X (fun ω => (Y ω, Z ω)) Y' hμ).2.2.2.1 hY
  have h5 := w053731 μ X Z Y
  linarith

private lemma w656302 (s : Finset Ω) (hs : s.Nonempty) : (w403676.v656763 s).w249543 := by
  refine ⟨fun _ => by simp [w403676.v656763], ?_⟩
  simp only [w403676.v656763, Finset.sum_const, nsmul_eq_mul]
  have : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  field_simp

end Laws

variable {K : Type} [Field K] [NumberField K]

def w072161 (K₁ : ℝ) : ℝ := 3 + Real.log (2 + 3 * K₁)

private lemma w771333 (q : HeightOneSpectrum (𝓞 K)) (k : ℤ) (x y : K) :
    w055047 q k x = w055047 q k y ↔ x - y ∈ w775179 q k := by
  constructor
  · intro h
    have hx : x ∈ w055047 q k x := by simp [w055047]
    rw [h] at hx
    exact hx
  · intro h
    ext z
    simp only [w055047, Set.mem_ofPred_eq]
    constructor
    · intro hz
      have := (w775179 q k).add_mem hz h
      simpa [sub_add_sub_cancel] using this
    · intro hz
      have := (w775179 q k).sub_mem hz h
      simpa [sub_sub_sub_cancel_left] using this

theorem w076774 (hE : w003576) {ε κ K₁ w241775 : ℝ} (hε : 0 < ε) (hK₁ : 0 < K₁) {R₀ : ℕ}
    {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : v750023 K} (hB : B.Nonempty)
    (hC : C.Nonempty) (w547986 : (0 : K) ∉ C) (hst : σ.w587621 P A B C ε κ R₀) {q : HeightOneSpectrum (𝓞 K)}
    (hq : q ∈ P) {Δ : ℕ} {m : K → ℤ} {κ₁ : ℝ} (w890153 : σ.w608146 B C q Δ m K₁ κ₁)
    (hy : (σ.v008408 B C).w974530 (fun ω => w055047 q (σ.n q + lift Δ) ω.2.1) (fun ω => v711957 P σ.n ω.2.1) ≤ w241775) :
    (σ.v008408 B C).w974530 (fun ω => (v538031 q m Δ ω.2.2, w055047 q (σ.n q + lift Δ + v538031 q m Δ ω.2.2) (ω.1 * ω.2.2)))
      (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) ≤ w072161 K₁ + (w072161 K₁ + w241775) / ε := by
  obtain ⟨hV, -, -, hnc⟩ := hst
  obtain ⟨w292845, w195694, w615769, w191572, w324791⟩ := hV
  obtain ⟨hΔ, hm, w354342, -⟩ := w890153
  have hμ : (σ.v008408 B C).w249543 := w656302 _ (w195694.product (hB.product hC))
  have hsupp : ∀ ω ∈ (σ.v008408 B C).supp, ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := fun ω hω => by
    simpa [v750023.v008408, w403676.v656763, Finset.mem_product] using hω
  have hg : 1 ≤ lift Δ := by simp only [lift, w364845]; omega
  set n' := Function.update σ.n q (σ.n q + lift Δ) with hn'
  have w294590 : ∀ x q', q' ≠ q → v711957 P n' x q' = v711957 P σ.n x q' := by
    intro x q' w713276
    simp only [v711957, hn', Function.update_of_ne w713276]
  have w688656 : ∀ x, v711957 P n' x q = w055047 q (σ.n q + lift Δ) x := by
    intro x
    rw [w985051 q n' x hq]
    simp [hn', w055047]
  have w222448 : ∀ a a', v711957 P n' a = v711957 P n' a' →
      v711957 P σ.n a = v711957 P σ.n a' ∧ a - a' ∈ w775179 q (σ.n q + lift Δ) := by
    intro a a' h
    have hq' : a - a' ∈ w775179 q (σ.n q + lift Δ) := by
      have := congrFun h q
      rw [w688656, w688656, w771333] at this
      exact this
    refine ⟨funext fun q' => ?_, hq'⟩
    by_cases w713276 : q' = q
    · subst w713276
      rw [w861951 q' σ.n a a' hq]
      exact w534520 q' (by omega) hq'
    · rw [← w294590 a q' w713276, ← w294590 a' q' w713276, h]
  have w378660 : ∀ a a', v711957 P σ.n a = v711957 P σ.n a' →
      w055047 q (σ.n q + lift Δ) a = w055047 q (σ.n q + lift Δ) a' → v711957 P n' a = v711957 P n' a' := by
    intro a a' h1 h2
    funext q'
    by_cases w713276 : q' = q
    · subst w713276
      rw [w688656, w688656, h2]
    · rw [w294590 a q' w713276, w294590 a' q' w713276, h1]
  let w859823 : K × K → ℤ × Set K := fun p =>
    (v538031 q m Δ p.2, w055047 q (σ.n q + lift Δ + v538031 q m Δ p.2) (p.1 * p.2))
  let mu' : Setoid K := ⟨fun c c' => σ.mu.r c c' ∧ v538031 q m Δ c = v538031 q m Δ c',
    ⟨fun c => ⟨σ.mu.iseqv.refl c, rfl⟩, fun h => ⟨σ.mu.iseqv.symm h.1, h.2.symm⟩,
      fun h h' => ⟨σ.mu.iseqv.trans h.1 h'.1, h.2.trans h'.2⟩⟩⟩
  let F' : Setoid (K × K) := ⟨fun p p' => σ.F.r p p' ∧ w859823 p = w859823 p',
    ⟨fun p => ⟨σ.F.iseqv.refl p, rfl⟩, fun h => ⟨σ.F.iseqv.symm h.1, h.2.symm⟩,
      fun h h' => ⟨σ.F.iseqv.trans h.1 h'.1, h.2.trans h'.2⟩⟩⟩
  let τ₁ : v750023 K := ⟨σ.A', n', σ.lam, mu', F'⟩
  let τ₂ : v750023 K := ⟨∅, σ.n, σ.lam, σ.mu, σ.F⟩
  have w497603 : v750023.v225906 P A C τ₁ := by
    refine ⟨w292845, w195694, ?_, ?_, ?_⟩
    · intro a ha a' ha' c hc c' hc' h
      exact ⟨w615769 a ha a' ha' c hc c' hc' h.1, congrArg Prod.fst h.2⟩
    · intro a ha a' ha' c hc c' hc' hz w952903
      refine ⟨w191572 a ha a' ha' c hc c' hc' hz w952903.1, ?_⟩
      show (v538031 q m Δ c, w055047 q (σ.n q + lift Δ + v538031 q m Δ c) (a * c)) =
        (v538031 q m Δ c', w055047 q (σ.n q + lift Δ + v538031 q m Δ c') (a' * c'))
      rw [w952903.2, hz]
    · intro a ha a' ha' c hc h
      obtain ⟨h1, h2⟩ := w222448 a a' h
      refine ⟨w324791 a ha a' ha' c hc h1, ?_⟩
      show (v538031 q m Δ c, w055047 q (σ.n q + lift Δ + v538031 q m Δ c) (a * c)) =
        (v538031 q m Δ c, w055047 q (σ.n q + lift Δ + v538031 q m Δ c) (a' * c))
      have hc0 : c ≠ 0 := fun h0 => w547986 (h0 ▸ hc)
      have := w368736 q h2 hc0
      rw [sub_mul] at this
      refine Prod.ext rfl ((w771333 _ _ _ _).2 ?_)
      exact w534520 q (by linarith [w048757 q m hΔ c]) this
  have w424931 : v750023.v155653 P A C σ τ₁ τ₂ := by
    refine ⟨w497603, Or.inl rfl, Finset.disjoint_empty_right _, Finset.union_empty _, ?_⟩
    intro τ hτ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl
    · refine ⟨fun q' => ?_, le_rfl, Setoid.le_def.2 fun h => h.1, Setoid.le_def.2 fun h => h.1⟩
      by_cases w713276 : q' = q
      · subst w713276
        show σ.n q' ≤ Function.update σ.n q' (σ.n q' + lift Δ) q'
        rw [Function.update_self]
        omega
      · show σ.n q' ≤ Function.update σ.n q (σ.n q + lift Δ) q'
        rw [Function.update_of_ne w713276]
    · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  have hcard : (#σ.A' : ℝ) ≠ 0 := by exact_mod_cast w195694.card_pos.ne'
  have w850081 : ∀ f : v750023 K → ℝ, v750023.v463997 σ τ₁ τ₂ f = f τ₁ := by
    intro f
    show (#σ.A' / #σ.A' : ℝ) * f τ₁ + (#(∅ : Finset K) / #σ.A' : ℝ) * f τ₂ = f τ₁
    rw [div_self hcard]
    simp
  have w773502 := hnc τ₁ τ₂
  unfold v750023.w163250 at w773502
  rw [w850081, w850081] at w773502
  set μ := σ.v008408 B C with w795119
  have w523915 : μ.w974530 (fun ω => v538031 q m Δ ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) ≤ w072161 K₁ := by
    set J : K × K × K → ℤ := fun ω => (v121985 q ω.2.2 - m ω.2.2) / w364845 Δ with w513829
    have hd := w278067 hΔ
    have h1 : μ.w974530 (fun ω => v538031 q m Δ ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) ≤
        μ.w974530 J (fun ω => Quotient.mk σ.mu ω.2.2) := by
      refine w664001 hE μ hμ _ _ _ fun ω hω ω' w399353 h => ?_
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have w171211 : m ω.2.2 = m ω'.2.2 := hm _ (hsupp ω hω).2.2 _ (hsupp ω' w399353).2.2 (Quotient.exact h1)
      show m ω.2.2 + w364845 Δ * J ω = m ω'.2.2 + w364845 Δ * J ω'
      rw [w171211, h2]
    have h2 := (hE μ J (fun ω => Quotient.mk σ.mu ω.2.2) J hμ).2.1
    have h3 := w705924.w701199 μ J hμ
    have w167635 : ∀ ω, |(J ω : ℝ)| ≤ |(v121985 q ω.2.2 : ℝ) - m ω.2.2| / w364845 Δ + 1 := by
      intro ω
      have e1 := Int.mul_ediv_add_emod (v121985 q ω.2.2 - m ω.2.2) (w364845 Δ)
      have e2 := Int.emod_nonneg (v121985 q ω.2.2 - m ω.2.2) hd.ne'
      have w694113 := Int.emod_lt_of_pos (v121985 q ω.2.2 - m ω.2.2) hd
      have hdR : (0 : ℝ) < w364845 Δ := by exact_mod_cast hd
      have key : (w364845 Δ : ℝ) * |(J ω : ℝ)| ≤ |(v121985 q ω.2.2 : ℝ) - m ω.2.2| + w364845 Δ := by
        have w791086 : (w364845 Δ : ℝ) * (J ω : ℝ) + ((v121985 q ω.2.2 - m ω.2.2) % w364845 Δ : ℤ) =
            (v121985 q ω.2.2 : ℝ) - m ω.2.2 := by exact_mod_cast e1
        have w376330 : (0 : ℝ) ≤ ((v121985 q ω.2.2 - m ω.2.2) % w364845 Δ : ℤ) := by exact_mod_cast e2
        have w447797 : (((v121985 q ω.2.2 - m ω.2.2) % w364845 Δ : ℤ) : ℝ) < w364845 Δ := by exact_mod_cast w694113
        rw [← abs_of_pos hdR, ← abs_mul, abs_of_pos hdR]
        have : (w364845 Δ : ℝ) * (J ω : ℝ) = ((v121985 q ω.2.2 : ℝ) - m ω.2.2) -
            ((v121985 q ω.2.2 - m ω.2.2) % w364845 Δ : ℤ) := by linarith
        rw [this]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg w376330]
        linarith
      rw [div_add_one hdR.ne', le_div_iff₀ hdR]
      linarith
    have w939195 : μ.v359787 (fun ω => |(J ω : ℝ)|) ≤ 1 + 3 * K₁ := by
      have hdR : (0 : ℝ) < w364845 Δ := by exact_mod_cast hd
      have w658379 : (Δ : ℝ) ≤ 3 * w364845 Δ := by
        have : (Δ : ℤ) ≤ 3 * w364845 Δ := by unfold w364845; omega
        exact_mod_cast this
      have hle : μ.v359787 (fun ω => |(J ω : ℝ)|) ≤
          μ.v359787 (fun ω => |(v121985 q ω.2.2 : ℝ) - m ω.2.2|) / w364845 Δ + 1 := by
        unfold w403676.v359787
        calc ∑ ω ∈ μ.supp, μ.w ω * |(J ω : ℝ)|
            ≤ ∑ ω ∈ μ.supp, μ.w ω * (|(v121985 q ω.2.2 : ℝ) - m ω.2.2| / w364845 Δ + 1) :=
              Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (w167635 ω) (hμ.1 ω)
          _ = (∑ ω ∈ μ.supp, μ.w ω * |(v121985 q ω.2.2 : ℝ) - m ω.2.2|) / w364845 Δ + ∑ ω ∈ μ.supp, μ.w ω := by
              rw [Finset.sum_div, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun ω _ => ?_
              ring
          _ = _ := by rw [hμ.2]
      have hK : μ.v359787 (fun ω => |(v121985 q ω.2.2 : ℝ) - m ω.2.2|) / w364845 Δ ≤ 3 * K₁ := by
        rw [div_le_iff₀ hdR]
        nlinarith
      linarith
    have w076856 : 0 ≤ μ.v359787 (fun ω => |(J ω : ℝ)|) :=
      Finset.sum_nonneg fun ω _ => mul_nonneg (hμ.1 ω) (abs_nonneg _)
    have h4 : Real.log (1 + μ.v359787 fun ω => |(J ω : ℝ)|) ≤ Real.log (2 + 3 * K₁) :=
      Real.log_le_log (by linarith) (by linarith)
    unfold w072161
    linarith
  have w128125 : σ.w630835 P B C - τ₁.w630835 P B C ≤ w241775 + w072161 K₁ := by
    have w239942 : σ.w630835 P B C = μ.w974530 (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, v711957 P σ.n ω.1)) +
        μ.w974530 (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) := rfl
    have w667311 : τ₁.w630835 P B C = μ.w974530 (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, v711957 P n' ω.1)) +
        μ.w974530 (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk mu' ω.2.2)) := rfl
    have c1 := w885316 hE μ hμ (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, v711957 P σ.n ω.1))
      (fun ω => (ω.1 + ω.2.1, v711957 P n' ω.1)) (fun ω => w055047 q (σ.n q + lift Δ) ω.1)
      (fun ω _ ω' _ h => by
        obtain ⟨-, h2⟩ := Prod.mk.inj h
        show w055047 q _ ω.1 = w055047 q _ ω'.1
        rw [h2])
      (fun ω _ ω' _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨w206190, h12⟩ := Prod.mk.inj h1
        show (ω.1 + ω.2.1, v711957 P n' ω.1) = (ω'.1 + ω'.2.1, v711957 P n' ω'.1)
        rw [w206190, w378660 _ _ h12 h2])
    have w243723 : μ.w974530 (fun ω => w055047 q (σ.n q + lift Δ) ω.1) (fun ω => (ω.1 + ω.2.1, v711957 P σ.n ω.1)) ≤
        μ.w974530 (fun ω => w055047 q (σ.n q + lift Δ) ω.2.1) (fun ω => (ω.1 + ω.2.1, v711957 P σ.n ω.1)) :=
      w664001 hE μ hμ _ _ _ fun ω _ ω' _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨w206190, -⟩ := Prod.mk.inj h1
        show w055047 q _ ω.1 = w055047 q _ ω'.1
        have h2' : w055047 q (σ.n q + lift Δ) ω.2.1 = w055047 q (σ.n q + lift Δ) ω'.2.1 := h2
        rw [w771333] at h2' ⊢
        have e : ω.1 - ω'.1 = -(ω.2.1 - ω'.2.1) := by linear_combination w206190
        rw [e]
        exact neg_mem h2'
    have w191430 := (hE μ (fun ω => w055047 q (σ.n q + lift Δ) ω.2.1) (fun ω => v711957 P σ.n ω.2.1)
      (fun ω => (ω.1 + ω.2.1, v711957 P σ.n ω.1)) hμ).2.2.2.1 (fun ω _ ω' _ h => by
        obtain ⟨w206190, h12⟩ := Prod.mk.inj h
        show v711957 P σ.n ω.2.1 = v711957 P σ.n ω'.2.1
        funext q'
        by_cases hq' : q' ∈ P
        · rw [w861951 q' σ.n _ _ hq']
          have := (w861951 q' σ.n _ _ hq').1 (congrFun h12 q')
          have e : ω.2.1 - ω'.2.1 = -(ω.1 - ω'.1) := by linear_combination w206190
          rw [e]
          exact neg_mem this
        · simp [v711957, hq'])
    have c2 := w885316 hE μ hμ (fun ω => ω.2.2)
      (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2))
      (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk mu' ω.2.2)) (fun ω => v538031 q m Δ ω.2.2)
      (fun ω _ ω' _ h => by
        obtain ⟨-, h2⟩ := Prod.mk.inj h
        show v538031 q m Δ ω.2.2 = v538031 q m Δ ω'.2.2
        rw [h2])
      (fun ω _ ω' _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨w206190, h12⟩ := Prod.mk.inj h1
        obtain ⟨w530583, w191841⟩ := Prod.mk.inj h12
        have hr : mu'.r ω.2.2 ω'.2.2 := ⟨Quotient.exact w191841, h2⟩
        show (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk mu' ω.2.2) =
          (ω'.1 * ω'.2.2, Quotient.mk σ.lam ω'.1, Quotient.mk mu' ω'.2.2)
        rw [w206190, w530583, Quotient.sound (s := mu') hr])
    have w258432 := (hE μ (fun ω => v538031 q m Δ ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2)
      (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) hμ).2.2.2.1 (fun ω _ ω' _ h => by
        obtain ⟨-, h2⟩ := Prod.mk.inj h
        obtain ⟨-, w209487⟩ := Prod.mk.inj h2
        exact w209487)
    rw [w239942, w667311]
    linarith
  have w169087 : μ.w974530 (fun ω => (v538031 q m Δ ω.2.2, w055047 q (σ.n q + lift Δ + v538031 q m Δ ω.2.2) (ω.1 * ω.2.2))) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) - w072161 K₁ ≤
      σ.w250974 P B C - τ₁.w250974 P B C := by
    have hp1 : σ.w250974 P B C = μ.w974530 (fun ω => ω.1) (fun ω => v711957 P σ.n ω.1) +
        μ.w974530 (fun ω => ω.2.1) (fun ω => v711957 P σ.n ω.2.1) +
        μ.w974530 (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        μ.w974530 (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
        μ.w974530 (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) := rfl
    have hp2 : τ₁.w250974 P B C = μ.w974530 (fun ω => ω.1) (fun ω => v711957 P n' ω.1) +
        μ.w974530 (fun ω => ω.2.1) (fun ω => v711957 P n' ω.2.1) +
        μ.w974530 (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        μ.w974530 (fun ω => ω.2.2) (fun ω => Quotient.mk mu' ω.2.2) +
        μ.w974530 (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk F' (ω.1, ω.2.2)) := rfl
    have g1 := (hE μ (fun ω => ω.1) (fun ω => v711957 P σ.n ω.1) (fun ω => v711957 P n' ω.1) hμ).2.2.2.1
      (fun ω _ ω' _ h => (w222448 _ _ h).1)
    have g2 := (hE μ (fun ω => ω.2.1) (fun ω => v711957 P σ.n ω.2.1) (fun ω => v711957 P n' ω.2.1) hμ).2.2.2.1
      (fun ω _ ω' _ h => (w222448 _ _ h).1)
    have w969539 := (hE μ (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) (fun ω => Quotient.mk mu' ω.2.2)
      hμ).2.2.2.1 (fun ω _ ω' _ h => by
        have hr : mu'.r ω.2.2 ω'.2.2 := Quotient.exact h
        exact Quotient.sound hr.1)
    have w120277 := w083274 hE μ hμ (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))
      (fun ω => Quotient.mk F' (ω.1, ω.2.2)) (fun ω => (v538031 q m Δ ω.2.2, w055047 q (σ.n q + lift Δ + v538031 q m Δ ω.2.2) (ω.1 * ω.2.2))) (fun ω _ ω' _ h => by
        have hr : F'.r (ω.1, ω.2.2) (ω'.1, ω'.2.2) := Quotient.exact h
        have w367731 : w859823 (ω.1, ω.2.2) = w859823 (ω'.1, ω'.2.2) := hr.2
        show (Quotient.mk σ.F (ω.1, ω.2.2), w859823 (ω.1, ω.2.2)) = (Quotient.mk σ.F (ω'.1, ω'.2.2), w859823 (ω'.1, ω'.2.2))
        rw [Quotient.sound (s := σ.F) hr.1, w367731])
    have w393090 : μ.w974530 (fun ω => (v538031 q m Δ ω.2.2, w055047 q (σ.n q + lift Δ + v538031 q m Δ ω.2.2) (ω.1 * ω.2.2))) (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), ω.1 * ω.2.2)) ≤
        μ.w974530 (fun ω => v538031 q m Δ ω.2.2) (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), ω.1 * ω.2.2)) :=
      w664001 hE μ hμ _ _ _ fun ω _ ω' _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨-, h12⟩ := Prod.mk.inj h1
        have h2' : v538031 q m Δ ω.2.2 = v538031 q m Δ ω'.2.2 := h2
        have w683721 : ω.1 * ω.2.2 = ω'.1 * ω'.2.2 := h12
        show (v538031 q m Δ ω.2.2, w055047 q (σ.n q + lift Δ + v538031 q m Δ ω.2.2) (ω.1 * ω.2.2)) =
          (v538031 q m Δ ω'.2.2, w055047 q (σ.n q + lift Δ + v538031 q m Δ ω'.2.2) (ω'.1 * ω'.2.2))
        rw [h2', w683721]
    have w002667 := (hE μ (fun ω => v538031 q m Δ ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2)
      (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), ω.1 * ω.2.2)) hμ).2.2.2.1 (fun ω hω ω' w399353 h => by
        obtain ⟨h1, -⟩ := Prod.mk.inj h
        exact Quotient.sound (w615769 _ (hsupp ω hω).1 _ (hsupp ω' w399353).1 _ (hsupp ω hω).2.2 _ (hsupp ω' w399353).2.2
          (Quotient.exact h1)))
    rw [hp1, hp2]
    linarith
  have hK₂ : 0 ≤ w072161 K₁ := by
    unfold w072161
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 + 3 * K₁ by linarith)
    linarith
  have w958467 : 0 ≤ w241775 :=
    le_trans (hE μ (fun ω => w055047 q (σ.n q + lift Δ) ω.2.1) (fun ω => v711957 P σ.n ω.2.1) (fun ω => ω) hμ).1 hy
  by_cases hlt : τ₁.w250974 P B C < σ.w250974 P B C
  · have hc : ¬ (σ.w630835 P B C - τ₁.w630835 P B C ≤ ε * (σ.w250974 P B C - τ₁.w250974 P B C)) :=
      fun h => w773502 ⟨w424931, h, Or.inl hlt⟩
    rw [not_le] at hc
    have h1 := mul_le_mul_of_nonneg_left w169087 hε.le
    have h2 : μ.w974530 (fun ω => (v538031 q m Δ ω.2.2, w055047 q (σ.n q + lift Δ + v538031 q m Δ ω.2.2) (ω.1 * ω.2.2))) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) - w072161 K₁ < (w072161 K₁ + w241775) / ε := by
      rw [lt_div_iff₀ hε]
      linarith
    linarith
  · rw [not_lt] at hlt
    have : 0 ≤ (w072161 K₁ + w241775) / ε := div_nonneg (by linarith) hε.le
    linarith

end w387988.w898504.w193132
