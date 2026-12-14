module

public import P.M16159
import P.M72847
import P.M60142

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p}

variable [W.IsDense] {D : v873289 W} {η l : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ]
theorem w266199 {n : ℕ} {E : σ → w131897 → ZMod (p ^ n)} (hE : w369767 fun ω α => E α ω)
    (g : Matrix σ σ (ZMod (p ^ n))) (hg : IsUnit g) : w075987 W n (fun α => v957874 (g α) E) = w075987 W n E ∧
      w075987 W n E = w381257 (Finset.range n) fun i => w851296 W fun ω α => v040221 p i (E α ω) :=
  ⟨(w210828 E hg).w267720 hE, w637279 hE⟩
theorem w713188 {n : ℕ} {E : σ → w131897 → ZMod (p ^ n)} (hE : w369767 fun ω α => E α ω) {B : w036615}
    (hB : B.Is fun ω α => E α ω) : ∃ w264715, w560912.w880964 (w075987 W n E) w264715 ∧ (w521195 (w075987 W n E) ∧ B.w662836 (w075987 W n E)) ∧
      (w521195 w264715 ∧ B.w662836 w264715) ∧ (∀ y, B.w932892 W y → w560912.w746031 (w075987 W n E) w264715 y) ∧
      ∀ i < n, ∀ y, v050344 (fun ω α => w117678 p i (E α ω)) y → w560912.w746031 (w075987 W n E) w264715 y :=
  w697326 hE hB
theorem w667821 {n : ℕ} {E : σ → w131897 → ZMod (p ^ (n + 1))} (hE : w369767 fun ω α => E α ω)
    (g : Matrix σ σ (ZMod (p ^ (n + 1)))) (hg : IsUnit g) (γ : σ → ℕ → ℝ → ℝ≥0) (hγ : ∀ α i, w485894 p (γ α i))
    (x : σ → W.M.F) (hx : ∀ α, v050344 (v957874 (g α) E) (x α))
    (h : ∀ α, w623087 (w532075 W (n + 1) (v957874 (g α) E)) (x α) (w901719 D (n + 1) (γ α) (v957874 (g α) E))) (hp : 3 ≤ p) :
    w623087 (w075987 W (n + 1) E) (w381257 Finset.univ x) (w381257 Finset.univ fun α =>
      w381257 (Finset.range (n + 1)) fun i => D.w173384 (γ α i) (w020511 i (g α) E)) := by
  have e : ∀ α, (w381257 (Finset.range (n + 1)) fun i => D.w173384 (γ α i) (w020511 i (g α) E)) =
      w901719 D (n + 1) (γ α) (w111980 (g α) E) :=
    fun α => w660159 fun i hi => by rw [w302150 _ _ (Finset.mem_range.1 hi)]
  simpa only [e] using w796551 hE hg hγ hx h hp
theorem w827520 {n : ℕ} {E : σ → w131897 → ZMod (p ^ n)} (hE : w369767 fun ω α => E α ω) {τ : Type} [Fintype τ] (i : τ ↪ σ)
    {x y : W.M.F} (hx : v050344 (fun ω β => E (i β) ω) x) (hy : v050344 (fun ω β => E (i β) ω) y) :
    w623087 (w075987 W n E) x y ↔ w623087 (w075987 W n (E ∘ i)) x y := by
  rw [w623087, w623087, w936189 hE i hx hy]
theorem w497352 (h : w478944 p η l) {j : ℕ} {ϱ : ℝ≥0} {γ} (hγ : w485894 p γ) {q y : w583508 W (j + 1)} (hq : Eqv q)
    (hy : Eqv y) (w770535 : ∀ L, w369767 L → w623087 (w532075 W (j + 1) L) (q L) (v201174 D η l j ϱ γ L))
    (ny : ∀ L, w369767 L → w623087 (w532075 W (j + 1) L) (y L) (v201174 D η l j ϱ 0 L)) {E₁ E₂ : w131897 → ZMod (p ^ (j + 1))}
    (hE : w369767 (v908891 E₁ E₂)) (C : Finset (OnePoint (ZMod p))) (s) :
    w225675 (v812354 p C (w501155 q y E₁ E₂) s) ^ 2 ≤
      2 * (C.card * ϱ) ^ 2 * (j * v489123 η) + ∫ μ, (w047797 C).choose μ (γ μ) ∂w099946 p ∧
    (2 * (C.card * ϱ) ^ 2 * (j * v489123 η) + ∫ μ, (w047797 C).choose μ (γ μ) ∂w099946 p ≤
        w225675 (v812354 p C (w501155 q y E₁ E₂) s) ^ 2 → 3 ≤ C.card → s ∉ C →
      w623087 (w075987 W (j + 1) ![E₁, E₂]) (v812354 p C (w501155 q y E₁ E₂) s)
        (((C.card : ℝ≥0) * ϱ) • w685730 D η l j E₁ E₂ ⊞₂ w551518 D η l j γ C E₁ E₂ s) ∧
      ∀ t : ℝ≥0, w521195 (v812354 p C (w501155 q y E₁ E₂) s ⊞₂ t • w075987 W (j + 1) ![E₁, E₂])) :=
  w992937 hE h hγ hq hy w770535 ny C s
theorem w767388.w790339 (h : w478944 p η l) {j : ℕ} {G : w583508 W j} (hG : w767388 D η l j G) {c ϱ : ℝ≥0} (w041845 : c ≤ ϱ)
    {E : w131897 → ZMod (p ^ j)} (hE : w369767 E) : v551651 W c (fun E => ϱ • G E) E = c • G E := by
  obtain ⟨E', h₂, ind⟩ := w264918 (ZMod (p ^ j)) hE.1
  have w745764 : w369767 (v908891 E E') := w250976.2 ⟨hE, h₂, ind.symm⟩
  obtain ⟨hL, w211100⟩ := ind.symm.w381272 hE fun a => Equiv.addRight a
  change w369767 fun ω => E ω + E' ω at hL
  change Indep (fun ω => E ω + E' ω) E' at w211100
  have eqv : Eqv fun E => ϱ • G E := fun g E hE => by rw [smul_comm, hG.w228972.eqv g E hE]
  have fix := fun L hL => hG.w228972.eqv.v062926 (E := L) hL
  rw [w295944 eqv c w745764]
  obtain ⟨mem, sq, -, -, close⟩ := w304560 (w140289 E).1 (w140289 E).2 (ϱ • G E' ⊞₂ c • w851296 W fun ω => E ω + E' ω)
  have upper : w225675 (w831599 E (ϱ • G E' ⊞₂ c • w851296 W fun ω => E ω + E' ω)) ^ 2 ≤
      w225675 (c • G E) * w225675 (w831599 E (ϱ • G E' ⊞₂ c • w851296 W fun ω => E ω + E' ω)) := by
    refine sq.symm.trans_le ?_
    cases j with
    | succ n =>
      have := hG.w980146 w745764 h w041845 mem
      rwa [w661912 (c • _)] at this
    | zero =>
      have zero : ∀ L, w369767 L → G L = 0 := fun L hL => w196176.1 (by simpa using hG.w803044 h hL)
      have zero' : w851296 W (fun ω => E ω + E' ω) = 0 := by rw [← w918709 (D := D) hL]; exact w715694 _
      rw [zero E' h₂, zero E hE, zero', w903466.v171606, w903466.v171606, w360789, w468558, w986523, zero_mul]
  have lower : w225675 (c • G E) ^ 2 ≤ w530770 (ϱ • G E' ⊞₂ c • w851296 W fun ω => E ω + E' ω) (c • G E) := by
    have w912468 : w762319 (w688233 D η l j) := w309439 fun _ => (w485894.const 1).v121055 (w856684 (p := p) η l).1
    have w464974 := (w140289 _).1.smul c _ (w912468.eqv.v062926 hL)
    have flat : c • G (fun ω => E ω + E' ω) ⊞₂ ϱ • G E' = c • G E ⊞₂ ϱ • G E' := by
      rw [← add_tsub_cancel_of_le w041845, ← w493080, ← w493080, ← w658576, ← w658576, hG.flat E E' w745764]
    rw [← (hG.v774571 h hL).1, w658576, (w408906 w211100.symm ((hG.w228972.w252960 _ h₂).smul ϱ)
      ((w140289 _).1.smul ϱ _ (fix _ h₂)) ((w140289 _).1.smul c _ (fix _ hL)) w464974).2, w661912 (ϱ • _), flat, w044525]
    have pos : ∀ u, w406324 u → 0 ≤ w530770 (c • G E) u := fun u hu => by
      rw [w126598]
      exact mul_nonneg c.2 (w398690 hG.w228972 hG.flat hE hu)
    have e₁ := w828581 (c • G E) (c • G E ⊞₂ ϱ • G E') (c • w688233 D η l j fun ω => E ω + E' ω)
    have e₂ := w828581 (c • G E) (c • G E) (ϱ • G E')
    rw [w206583] at e₂
    linarith [pos _ (w464974.w982659 hL.1), pos _ (((w140289 _).1.smul ϱ _ (fix _ h₂)).w982659 h₂.1)]
  have := close _ ((w140289 E).1.smul c _ (fix E hE))
  rw [w831599] at upper ⊢
  refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
  nlinarith [sq_nonneg (w225675 (c • G E) - w225675 (proj {y | v050344 E y} (ϱ • G E' ⊞₂ c • w851296 W fun ω => E ω + E' ω)))]
theorem w767388.w092074 (h : w478944 p η l) {j : ℕ} {G : w583508 W j} (hG : w767388 D η l j G) {c ϱ : ℝ≥0} (w041845 : c ≤ ϱ)
    {E : w131897 → ZMod (p ^ (j + 1))} {E' : w131897 → ZMod (p ^ j)} (hE : w369767 (v908891 E E')) :
    w831599 E (c • w851296 W (fun ω => E ω + up p j (E' ω)) ⊞₂ ϱ • G E') = c • w419586 G E := by
  obtain ⟨h₁, h₂, h₁₂⟩ := w250976.1 hE
  have split : w369767 (v908891 (w117678 p 0 ∘ E) (w467582 p j ∘ E)) :=
    h₁.comp (w546029 (Equiv.ofBijective _ (w660867 j)))
  obtain ⟨u₀, u₁, ind⟩ := w250976.1 split
  have back : w704569 E (v908891 (w117678 p 0 ∘ E) (w467582 p j ∘ E)) := fun _ _ e => (w660867 j).1 e
  have w942221 : w704569 (v908891 (w117678 p 0 ∘ E) (w467582 p j ∘ E)) E := fun _ _ e => by simp [e]
  have w351816 : Indep (w117678 p 0 ∘ E) (v908891 E' (w467582 p j ∘ E)) :=
    ((h₁₂.symm.mono (fun _ _ e => e) w942221).v084743 ind).2
  have w461016 : Indep (w467582 p j ∘ E) E' := h₁₂.mono (fun _ _ => congrArg _) fun _ _ e => e
  have hL := (w461016.w381272 u₁ fun a => Equiv.addRight a).1
  change w369767 fun ω => (w467582 p j ∘ E) ω + E' ω at hL
  have low : w704569 (fun ω => (w467582 p j ∘ E) ω + E' ω) (v908891 E' (w467582 p j ∘ E)) := fun _ _ e =>
    congrArg (fun a => a.2 + a.1) e
  have w772004 : w851296 W (fun ω => E ω + up p j (E' ω)) = w851296 W (w117678 p 0 ∘ E) ⊞₂ w851296 W fun ω => (w467582 p j ∘ E) ω + E' ω := by
    rw [← (w878789 (w351816.mono (fun _ _ e => e) low)).1]
    refine w715882 (fun ω ω' e => (w660867 j).1 ?_) fun ω ω' e => ?_
    · simp only [w202074]
      exact e
    · have := congrArg (fun a => (w117678 p 0 a, w467582 p j a)) e
      simp only [w202074] at this
      exact this
  have n₀ := (w386961 (W := W) u₀.1).smul c
  have f₀ := (w140289 _).1.smul c _ (w866599 (W := W) u₀.1)
  have fL := (w140289 _).1.smul c _ ((w866599 (W := W) hL.1).mono low)
  have w605166 := (w140289 (v908891 E' (w467582 p j ∘ E))).1.smul ϱ _ ((hG.w228972.eqv.v062926 h₂).mono fun _ _ => congrArg Prod.fst)
  have eqv : Eqv fun E => ϱ • G E := fun g E hE => by rw [smul_comm, hG.w228972.eqv g E hE]
  rw [w772004, w658576, ← (w408906 w351816 n₀ f₀ fL w605166).2, w542026 back w942221,
    w680648 w351816 (fun _ _ => congrArg Prod.snd) n₀ f₀ ((w140289 _).1.box _ fL _ w605166), w661912 _ (ϱ • _),
    ← w295944 eqv c (w250976.2 ⟨u₁, h₂, w461016⟩), hG.w790339 h w041845 u₁, w419586, w658576]

end w357961.w080701
