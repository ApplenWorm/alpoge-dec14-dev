module
public import P.M09629
public import P.M95344
public import P.M68743
public import P.M50492

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061 w387988.w233111
open w670025 w895777


private lemma w911097 (w403742 : w189488) (w875129 : w389901) (w808183 : w544233 w110500)
    {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : v354052 F K) (y : K) (H : ℝ)
    (q : 𝓑.v185394 → v566686 F K) (M : Type) [DecidableEq M] (P : v499093 𝓑.D (𝓑.v185394 ⊕ M))
    (j : 𝓑.v185394 ↪ M) (o : M) (a₀ a₁ : 𝓑.v185394) (x : M → v566686 F K) (z : v294081 P.L F) (i₀ : M)
    (hK : w030724 F K) (w387345 : 𝓑.v374654) (hi₀ : i₀ ∉ insert o (Set.range j))
    (w618899 : ∀ i, w712604 𝓑 y H (x i)) (hz : w112320 P z (Sum.elim q x))
    (w557112 : (Matrix.of fun b c => v080867 (x (j c)) (𝓑.s b)).det ≠ 0)
    (w227239 : ∀ a, z.val (w495069 P j a o) ≠ 0)
    (w926297 : ∀ i ∉ insert o (Set.range j),
      z.val (w495069 P j a₀ i) ≠ 0 ∧ z.val (v739766 P j o a₀ a₁ i) ≠ 0) :
    ∃ (w413139 : F[X][X]) (w684822 w660904 : K) (e : ℕ) (eqv : Fin (w236986 F K) ≃ 𝓑.v185394),
      e ≤ w110500 (w236986 F K) ∧
      w887255 w413139 w684822 w660904 ∧ w027929 w413139 (w110500 (w236986 F K)) ∧ w413139.IsPrimitive ∧
      ∀ i ∉ insert o (Set.range j), w413139.evalEval (z.val (v455516 P j o a₀ a₁ i))
        (∑ a : Fin (w236986 F K), (e : F) ^ (a : ℕ) *
          (z.val (v739766 P j o a₀ a₁ i₀) / z.val (v739766 P j o a₀ a₁ i) *
            z.val (v455516 P j o a₀ (eqv a) i))) = 0 := by
  classical
  have hφ : ∀ i, ∃ φ : (x i).1 →+* F, (∀ f : (x i).1, φ f = v080867 (x i) f) ∧
      (∀ c : F, v080867 (x i) (algebraMap F K c) = c) ∧ ∀ f, v080867 (x i) f ≠ 0 → f⁻¹ ∈ (x i).1 :=
    fun i => (w403742 F K).1 (x i)
  choose φ w103759 hφc w096076 using hφ
  obtain ⟨w935327, -, -, hgen, hbij⟩ := w875129 F K 𝓑
  have w333139 : w236986 F K = Fintype.card 𝓑.v185394 := hgen w387345
  have w040900 : ∀ g : K, KaehlerDifferential.D F K g = 𝓑.D g • KaehlerDifferential.D F K 𝓑.t :=
      fun g => by
    obtain ⟨h, hh⟩ := hbij.2 (KaehlerDifferential.D F K g)
    have := congrArg 𝓑.D.liftKaehlerDifferential hh
    simp only [map_smul, Derivation.liftKaehlerDifferential_comp_D, 𝓑.w308399, smul_eq_mul,
      mul_one] at this
    rw [← hh, this]
  have ht_mem : ∀ i, 𝓑.t ∈ (x i).1 := fun i => ((w618899 i).2.2 𝓑.t (Or.inl rfl)).1
  have hs_mem : ∀ i b, 𝓑.s b ∈ (x i).1 := fun i b =>
    mul_mem (pow_mem (ht_mem i) _) ((w618899 i).2.2 _ (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
  have w638986 : ∀ i b, 𝓑.D (𝓑.s b) ∈ (x i).1 := fun i b => (w618899 i).1 _ (hs_mem i b)
  have w329239 : ∀ i (c : F), algebraMap F K c ∈ (x i).1 := fun i c => (x i).2.1 c
  have w619250 : ∀ i b, P.x (.inr i) (𝓑.s b) ∈ z.A ∧
      z.val (P.x (.inr i) (𝓑.s b)) = v080867 (x i) (𝓑.s b) :=
    fun i b => hz.mem (.inr i) _ (hs_mem i b)
  have w393762 : ∀ i b, P.x (.inr i) (𝓑.D (𝓑.s b)) ∈ z.A ∧
      z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) = v080867 (x i) (𝓑.D (𝓑.s b)) :=
    fun i b => hz.mem (.inr i) _ (w638986 i b)
  set V : Matrix 𝓑.v185394 𝓑.v185394 F := Matrix.of fun b c => v080867 (x (j c)) (𝓑.s b) with hV
  have hγ : ∀ a b, w006719 P j a b ∈ z.A ∧ z.val (w006719 P j a b) = V⁻¹ a b := by
    intro a b
    let w774157 : Matrix 𝓑.v185394 𝓑.v185394 z.A := fun b' c => ⟨v821038 P (.inr (j c)) b', (w619250 (j c) b').1⟩
    have h2 : z.φ.mapMatrix w774157 = V := by
      ext b' c
      change z.φ ⟨_, (w619250 (j c) b').1⟩ = v080867 (x (j c)) (𝓑.s b')
      rw [← w732165 z (w619250 (j c) b').1]
      exact (w619250 (j c) b').2
    have w672845 : z.val (w774157.det : P.L) = V.det := by
      rw [w732165 z w774157.det.2, ← h2, ← RingHom.map_det]
    have hinv : (w774157.det : P.L)⁻¹ ∈ z.A := hz.inv _ w774157.det.2 (by rw [w672845]; exact w557112)
    have hdc : w006719 P j a b = (w774157.det : P.L)⁻¹ * (w774157.adjugate a b : P.L) := by
      have h1 : (Matrix.of fun b' c => v821038 P (.inr (j c)) b') = z.A.subtype.mapMatrix w774157 := rfl
      simp only [w006719, h1, Matrix.inv_def, ← RingHom.map_det, ← RingHom.map_adjugate,
        Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
      rfl
    rw [hdc]
    refine ⟨mul_mem hinv (w774157.adjugate a b).2, ?_⟩
    rw [w827428 z hinv (w774157.adjugate a b).2,
      w376533 z w774157.det.2 hinv (by rw [w672845]; exact w557112), w672845,
      w732165 z (w774157.adjugate a b).2, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply,
      smul_eq_mul, ← h2, ← RingHom.map_adjugate]
    rfl
  have w553822 : ∀ a i, w495069 P j a i ∈ z.A ∧
      z.val (w495069 P j a i) = ∑ b, V⁻¹ a b * v080867 (x i) (𝓑.s b) := by
    intro a i
    have h := w767479 z Finset.univ (fun b => w006719 P j a b * v821038 P (.inr i) b)
      (fun b _ => mul_mem (hγ a b).1 (w619250 i b).1)
    refine ⟨h.1, ?_⟩
    rw [w495069, h.2]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [w827428 z (b := v821038 P (.inr i) b) (hγ a b).1 (w619250 i b).1, (hγ a b).2]
    exact congrArg (V⁻¹ a b * ·) (w619250 i b).2
  have w171643 : ∀ a, ∀ i ∉ Set.range j, P.pd (.inr i) (w495069 P j a i) ∈ z.A ∧
      z.val (P.pd (.inr i) (w495069 P j a i)) = ∑ b, V⁻¹ a b * v080867 (x i) (𝓑.D (𝓑.s b)) := by
    intro a i hi
    rw [w772305.w314573 P j hi]
    have h := w767479 z Finset.univ (fun b => w006719 P j a b * P.x (.inr i) (𝓑.D (𝓑.s b)))
      (fun b _ => mul_mem (hγ a b).1 (w393762 i b).1)
    refine ⟨h.1, h.2.trans (Finset.sum_congr rfl fun b _ => ?_)⟩
    rw [w827428 z (hγ a b).1 (w393762 i b).1, (hγ a b).2, (w393762 i b).2]
  let l : 𝓑.v185394 → K := fun a => ∑ b, algebraMap F K (V⁻¹ a b) * 𝓑.s b
  have hl : ∀ a i, l a ∈ (x i).1 ∧ v080867 (x i) (l a) = z.val (w495069 P j a i) := by
    intro a i
    have h := w393473 (w103759 i) Finset.univ (fun b => algebraMap F K (V⁻¹ a b) * 𝓑.s b)
      (fun b _ => mul_mem (w329239 i _) (hs_mem i b))
    refine ⟨h.1, h.2.trans ?_⟩
    rw [(w553822 a i).2]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [w469884 (w103759 i) (w329239 i _) (hs_mem i b), hφc]
  have w536492 : ∀ a, 𝓑.D (l a) = ∑ b, algebraMap F K (V⁻¹ a b) * 𝓑.D (𝓑.s b) := by
    intro a
    simp only [l, map_sum, Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, mul_zero,
      add_zero]
  have w785565 : ∀ a, ∀ i ∉ Set.range j, 𝓑.D (l a) ∈ (x i).1 ∧
      v080867 (x i) (𝓑.D (l a)) = z.val (P.pd (.inr i) (w495069 P j a i)) := by
    intro a i hi
    rw [w536492]
    have h := w393473 (w103759 i) Finset.univ (fun b => algebraMap F K (V⁻¹ a b) * 𝓑.D (𝓑.s b))
      (fun b _ => mul_mem (w329239 i _) (w638986 i b))
    refine ⟨h.1, h.2.trans ?_⟩
    rw [(w171643 a i hi).2]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [w469884 (w103759 i) (w329239 i _) (w638986 i b), hφc]
  have w525962 : ∀ a i, z.val (w495069 P j a i) ≠ 0 → (w495069 P j a i)⁻¹ ∈ z.A ∧
      z.val (w495069 P j a i)⁻¹ = (z.val (w495069 P j a i))⁻¹ := fun a i h =>
    ⟨hz.inv _ (w553822 a i).1 h, w376533 z (w553822 a i).1 (hz.inv _ (w553822 a i).1 h) h⟩
  have w775088 : ∀ a i, z.val (w495069 P j a₀ i) ≠ 0 → v455516 P j o a₀ a i ∈ z.A ∧
      z.val (v455516 P j o a₀ a i) = z.val (w495069 P j a i) / z.val (w495069 P j a o) /
        (z.val (w495069 P j a₀ i) / z.val (w495069 P j a₀ o)) := by
    intro a i hi
    obtain ⟨m1, v1⟩ := w525962 a o (w227239 a)
    obtain ⟨w066881, v2⟩ := w525962 a₀ o (w227239 a₀)
    have w894543 : w495069 P j a₀ i * (w495069 P j a₀ o)⁻¹ ∈ z.A := mul_mem (w553822 a₀ i).1 w066881
    have v3 : z.val (w495069 P j a₀ i * (w495069 P j a₀ o)⁻¹) ≠ 0 := by
      rw [w827428 z (w553822 a₀ i).1 w066881, v2]
      exact mul_ne_zero hi (inv_ne_zero (w227239 a₀))
    have w258653 := hz.inv _ w894543 v3
    have e : v455516 P j o a₀ a i = w495069 P j a i * (w495069 P j a o)⁻¹ *
        (w495069 P j a₀ i * (w495069 P j a₀ o)⁻¹)⁻¹ := by
      simp only [v455516, div_eq_mul_inv]
    rw [e]
    refine ⟨mul_mem (mul_mem (w553822 a i).1 m1) w258653, ?_⟩
    rw [w827428 z (mul_mem (w553822 a i).1 m1) w258653, w827428 z (w553822 a i).1 m1, w376533 z w894543 w258653 v3,
      w827428 z (w553822 a₀ i).1 w066881, v1, v2]
    simp only [div_eq_mul_inv]
  have w755169 : ∀ i, i ≠ o → i ∉ Set.range j → w495069 P j a₀ i ≠ 0 →
      w495069 P j a₁ o ≠ 0 → w495069 P j a₀ o ≠ 0 →
      v739766 P j o a₀ a₁ i * w495069 P j a₀ i ^ 3 * w495069 P j a₁ o =
        w495069 P j a₀ o * (P.pd (.inr i) (w495069 P j a₁ i) * w495069 P j a₀ i -
          w495069 P j a₁ i * P.pd (.inr i) (w495069 P j a₀ i)) := by
    intro i w152338 hi h0 h1 h2
    have hr : v455516 P j o a₀ a₁ i =
        w495069 P j a₀ o / w495069 P j a₁ o * w495069 P j a₁ i / w495069 P j a₀ i := by
      simp only [v455516, div_eq_mul_inv, mul_inv, inv_inv]
      ring
    have hκ : P.pd (.inr i) (w495069 P j a₀ o / w495069 P j a₁ o) = 0 := by
      simp [Derivation.leibniz_div, w772305.w889556 P j hi w152338]
    rw [v739766, hr, Derivation.leibniz_div, Derivation.leibniz, hκ]
    simp only [smul_eq_mul, mul_zero, add_zero]
    field_simp
  have w897748 : ∀ i ∉ insert o (Set.range j), i ≠ o ∧ i ∉ Set.range j := fun i hi =>
    ⟨fun h => hi (h ▸ Set.mem_insert _ _), fun h => hi (Set.mem_insert_of_mem _ h)⟩
  have w784412 : ∀ i ∉ insert o (Set.range j), v739766 P j o a₀ a₁ i ∈ z.A ∧
      z.val (v739766 P j o a₀ a₁ i) * z.val (w495069 P j a₀ i) ^ 3 * z.val (w495069 P j a₁ o) =
        z.val (w495069 P j a₀ o) * (z.val (P.pd (.inr i) (w495069 P j a₁ i)) *
          z.val (w495069 P j a₀ i) - z.val (w495069 P j a₁ i) *
            z.val (P.pd (.inr i) (w495069 P j a₀ i))) := by
    intro i hi
    obtain ⟨w152338, hij⟩ := w897748 i hi
    have h0 := (w926297 i hi).1
    have w093127 := (w775088 a₁ i h0).1
    have m768693 := (w525962 a₀ i h0).1
    have ms : v739766 P j o a₀ a₁ i ∈ z.A := by
      rw [v739766, div_eq_mul_inv]
      exact mul_mem (hz.w050415 _ _ w093127) m768693
    refine ⟨ms, ?_⟩
    have e := congrArg z.val (w755169 i w152338 hij (w303431 z h0)
      (w303431 z (w227239 a₁))
      (w303431 z (w227239 a₀)))
    have m0 := (w553822 a₀ i).1
    have m1 := (w553822 a₁ i).1
    have p0 := (w171643 a₀ i hij).1
    have p1 := (w171643 a₁ i hij).1
    rwa [w827428 z (mul_mem ms (pow_mem m0 3)) (w553822 a₁ o).1, w827428 z ms (pow_mem m0 3),
      w662532 z m0, w827428 z (w553822 a₀ o).1 (sub_mem (mul_mem p1 m0) (mul_mem m1 p0)),
      w550124 z (mul_mem p1 m0) (mul_mem m1 p0), w827428 z p1 m0, w827428 z m1 p0] at e
  set κ : F := z.val (w495069 P j a₀ o) / z.val (w495069 P j a₁ o) with hκ
  set w684822 : K := algebraMap F K κ * l a₁ / l a₀ with w082701
  have w308160 : ∀ i ∉ insert o (Set.range j), v080867 (x i) (l a₀) ≠ 0 := fun i hi => by
    rw [(hl a₀ i).2]
    exact (w926297 i hi).1
  have w911238 : l a₀ ≠ 0 := w608315 (w103759 i₀) (w308160 i₀ hi₀)
  have w216441 : ∀ i ∉ insert o (Set.range j), (l a₀)⁻¹ ∈ (x i).1 ∧
      v080867 (x i) (l a₀)⁻¹ = (v080867 (x i) (l a₀))⁻¹ := fun i hi =>
    ⟨w096076 i _ (w308160 i hi), w259337 (w103759 i) (hl a₀ i).1 (w096076 i _ (w308160 i hi)) (w308160 i hi)⟩
  have w514787 : ∀ i ∉ insert o (Set.range j), w684822 ∈ (x i).1 ∧
      v080867 (x i) w684822 = z.val (v455516 P j o a₀ a₁ i) := by
    intro i hi
    have e : w684822 = algebraMap F K κ * l a₁ * (l a₀)⁻¹ := by rw [w082701, div_eq_mul_inv]
    rw [e]
    have m := mul_mem (w329239 i κ) (hl a₁ i).1
    refine ⟨mul_mem m (w216441 i hi).1, ?_⟩
    rw [w469884 (w103759 i) m (w216441 i hi).1, w469884 (w103759 i) (w329239 i κ) (hl a₁ i).1, hφc,
      (w216441 i hi).2, (hl a₁ i).2, (hl a₀ i).2, (w775088 a₁ i (w926297 i hi).1).2, hκ]
    have := w227239 a₀
    have := w227239 a₁
    have := (w926297 i hi).1
    field_simp
  have w169422 : 𝓑.D w684822 * l a₀ ^ 2 =
      algebraMap F K κ * (𝓑.D (l a₁) * l a₀ - l a₁ * 𝓑.D (l a₀)) := by
    rw [w082701, Derivation.leibniz_div, Derivation.leibniz, Derivation.map_algebraMap]
    simp only [smul_eq_mul, mul_zero, add_zero]
    field_simp
  have w337055 : ∀ i ∉ insert o (Set.range j), 𝓑.D w684822 ∈ (x i).1 ∧
      v080867 (x i) (𝓑.D w684822) = z.val (v739766 P j o a₀ a₁ i) * z.val (w495069 P j a₀ i) := by
    intro i hi
    obtain ⟨w152338, hij⟩ := w897748 i hi
    have w401937 := (w618899 i).1 _ (w514787 i hi).1
    refine ⟨w401937, ?_⟩
    have e := congrArg (v080867 (x i)) w169422
    obtain ⟨m0, v0⟩ := hl a₀ i
    obtain ⟨m1, v1⟩ := hl a₁ i
    obtain ⟨d0, w579066⟩ := w785565 a₀ i hij
    obtain ⟨d1, w247127⟩ := w785565 a₁ i hij
    rw [w469884 (w103759 i) w401937 (pow_mem m0 2), w925038 (w103759 i) m0,
      w469884 (w103759 i) (w329239 i κ) (sub_mem (mul_mem d1 m0) (mul_mem m1 d0)), hφc,
      w949383 (w103759 i) (mul_mem d1 m0) (mul_mem m1 d0), w469884 (w103759 i) d1 m0,
      w469884 (w103759 i) m1 d0, v0, v1, w579066, w247127] at e
    have hs := (w784412 i hi).2
    have h0 := (w926297 i hi).1
    have h1 := w227239 a₁
    have h2 := w227239 a₀
    rw [hκ] at e
    have key : (v080867 (x i) (𝓑.D w684822) - z.val (v739766 P j o a₀ a₁ i) * z.val (w495069 P j a₀ i)) *
        (z.val (w495069 P j a₀ i) ^ 2 * z.val (w495069 P j a₁ o)) = 0 := by
      field_simp at e
      linear_combination e - hs
    exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_right (mul_ne_zero (pow_ne_zero _ h0) h1))
  have w509826 : 𝓑.D w684822 ≠ 0 := w608315 (w103759 i₀) (by
    rw [(w337055 i₀ hi₀).2]
    exact mul_ne_zero (w926297 i₀ hi₀).2 (w926297 i₀ hi₀).1)
  have w592256 : Transcendental F w684822 := fun halg => by
    obtain ⟨c, hc⟩ := hK.2 _ halg
    exact w509826 (by rw [← hc]; exact 𝓑.D.map_algebraMap c)
  have hreg : ∀ (c : F) (a : 𝓑.v185394),
      (algebraMap F K c * l a) • KaehlerDifferential.D F K 𝓑.t ∈ w097822 F K := by
    intro c a
    simp only [l, Finset.mul_sum, Finset.sum_smul]
    refine Submodule.sum_mem _ fun b _ => ?_
    rw [← mul_assoc, ← map_mul, mul_smul, algebraMap_smul]
    exact Submodule.smul_mem _ _ (w387345 b)
  have w355452 : ∀ (f : K) (c : F) (a : 𝓑.v185394), f * 𝓑.D w684822 = algebraMap F K c * l a →
      v024771 F w684822 f := fun f c a hf => by
    unfold v024771
    rw [w040900 w684822, smul_smul, hf]
    exact hreg c a
  set s : K := l a₀ / 𝓑.D w684822 with w333378
  have hs0 : s ≠ 0 := div_ne_zero w911238 w509826
  have w488086 : v024771 F w684822 s :=
    w355452 s 1 a₀ (by rw [w333378, div_mul_cancel₀ _ w509826, map_one, one_mul])
  have w840378 : v024771 F w684822 (w684822 * s) := w355452 _ κ a₁ (by
    rw [w333378, mul_assoc, div_mul_cancel₀ _ w509826, w082701, div_mul_cancel₀ _ w911238])
  set scale : 𝓑.v185394 → F := fun a => z.val (v739766 P j o a₀ a₁ i₀) * z.val (w495069 P j a₀ o) /
    z.val (w495069 P j a o) with w002772
  have w269974 : ∀ a, scale a ≠ 0 := fun a =>
    div_ne_zero (mul_ne_zero (w926297 i₀ hi₀).2 (w227239 a₀)) (w227239 a)
  set σ' : 𝓑.v185394 → K := fun a => algebraMap F K (scale a) * l a / 𝓑.D w684822 with w988305
  have w396779 : ∀ a, v024771 F w684822 (σ' a) := fun a => w355452 _ (scale a) a (div_mul_cancel₀ _ w509826)
  have w054926 : LinearIndependent F σ' := by
    rw [Fintype.linearIndependent_iff] at w935327 ⊢
    intro g hg a
    have h1 : ∀ a, g a • σ' a * 𝓑.D w684822 = ∑ b, algebraMap F K (g a * scale a * V⁻¹ a b) * 𝓑.s b := by
      intro a
      rw [smul_mul_assoc, w988305, div_mul_cancel₀ _ w509826, Algebra.smul_def, Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul, map_mul]
      ring
    have h2 : ∑ b, (∑ a, g a * scale a * V⁻¹ a b) • 𝓑.s b = 0 := by
      have h3 : (∑ a, g a • σ' a) * 𝓑.D w684822 = 0 := by rw [hg, zero_mul]
      rw [Finset.sum_mul] at h3
      simp only [h1] at h3
      rw [Finset.sum_comm] at h3
      rw [← h3]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun a _ => Algebra.smul_def _ _
    have h3 := w935327 _ h2
    have w573381 : Matrix.vecMul (fun a => g a * scale a) V⁻¹ = 0 := funext fun b => by
      simpa [Matrix.vecMul, dotProduct] using h3 b
    have h4 : Matrix.vecMul (Matrix.vecMul (fun a => g a * scale a) V⁻¹) V = Matrix.vecMul 0 V := by
      rw [w573381]
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr w557112),
      Matrix.vecMul_one,
      Matrix.zero_vecMul] at h4
    exact (mul_eq_zero.mp (congrFun h4 a)).resolve_right (w269974 a)
  let eqv : Fin (w236986 F K) ≃ 𝓑.v185394 := (finCongr w333139).trans (Fintype.equivFin _).symm
  obtain ⟨e, w413139, he, w391614, w795580, hprim⟩ := w808183 F K hK w684822 s w592256 hs0 w488086 w840378 (σ' ∘ eqv)
    (w054926.comp _ eqv.injective) (fun a => w396779 (eqv a))
  refine ⟨w413139, w684822, _, e, eqv, he, w391614, w795580, hprim, fun i hi => ?_⟩
  obtain ⟨w125672, w307445⟩ := w514787 i hi
  obtain ⟨w401937, w653931⟩ := w337055 i hi
  have hD0 : v080867 (x i) (𝓑.D w684822) ≠ 0 := by
    rw [w653931]
    exact mul_ne_zero (w926297 i hi).2 (w926297 i hi).1
  have w688530 : (𝓑.D w684822)⁻¹ ∈ (x i).1 := w096076 i _ hD0
  have w835889 := w259337 (w103759 i) w401937 w688530 hD0
  have w346909 : ∀ a, σ' a ∈ (x i).1 ∧ v080867 (x i) (σ' a) =
      z.val (v739766 P j o a₀ a₁ i₀) / z.val (v739766 P j o a₀ a₁ i) * z.val (v455516 P j o a₀ a i) := by
    intro a
    have e1 : σ' a = algebraMap F K (scale a) * l a * (𝓑.D w684822)⁻¹ := div_eq_mul_inv _ _
    have m := mul_mem (w329239 i (scale a)) (hl a i).1
    rw [e1]
    refine ⟨mul_mem m w688530, ?_⟩
    rw [w469884 (w103759 i) m w688530, w469884 (w103759 i) (w329239 i _) (hl a i).1, hφc, w835889, w653931,
      (hl a i).2, (w775088 a i (w926297 i hi).1).2, w002772]
    have := w227239 a
    have := w227239 a₀
    have := (w926297 i hi).1
    have := (w926297 i hi).2
    field_simp
  have w462571 : ∀ m : ℕ, (e : K) ^ m ∈ (x i).1 ∧ v080867 (x i) ((e : K) ^ m) = (e : F) ^ m := by
    intro m
    have h : (e : K) ^ m = algebraMap F K ((e : F) ^ m) := by simp
    rw [h]
    exact ⟨w329239 i _, hφc i _⟩
  have w336925 := w393473 (w103759 i) Finset.univ
    (fun a : Fin (w236986 F K) => (σ' ∘ eqv) a * (e : K) ^ a.val)
    (fun a _ => mul_mem (w346909 (eqv a)).1 (w462571 a.val).1)
  have w137697 := w538640 (w103759 i) (hφc i) w413139 w125672 w336925.1 w391614.root
  rw [w307445, w336925.2] at w137697
  convert w137697 using 2
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Function.comp_apply, w469884 (w103759 i) (w346909 (eqv a)).1 (w462571 a.val).1, (w462571 a.val).2,
    (w346909 (eqv a)).2, mul_comm]

theorem w698639 : w347417 := by
  intro w403742 w875129 w808183 G G' hL F K _ _ _ _ 𝓑 y H B q M _ _ P j o a₀ a₁ x z hK w387345 _ hcard w618899 hz w557112
    w227239 w926297
  classical
  obtain ⟨-, -, -, hgen, -⟩ := w875129 F K 𝓑
  have w249795 : w236986 F K = Fintype.card 𝓑.v185394 := hgen w387345
  let good : Finset M := Finset.univ.filter fun i => i ∉ insert o (Set.range j)
  have w180350 : 2 * w110500 (w236986 F K) ^ 2 + 1 ≤ good.card := by
    have h1 : (insert o (Finset.univ.map j)).card ≤ Fintype.card 𝓑.v185394 + 1 :=
      (Finset.card_insert_le _ _).trans (by rw [Finset.card_map, Finset.card_univ])
    have h2 : Finset.univ \ insert o (Finset.univ.map j) ⊆ good := fun i hi => by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map,
        not_or, not_exists] at hi
      simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_insert_iff,
        Set.mem_range, not_or, not_exists]
      exact ⟨hi.1, fun x hx => hi.2 x (by simpa using hx)⟩
    have h3 := Finset.card_le_card_sdiff_add_card (s := (Finset.univ : Finset M))
      (t := insert o (Finset.univ.map j))
    have h4 := Finset.card_le_card h2
    rw [Finset.card_univ] at h3
    generalize w110500 (w236986 F K) ^ 2 = r at *
    omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < good.card)
  have hgd : ∀ {i}, i ∈ good → i ∉ insert o (Set.range j) := fun hi => (Finset.mem_filter.mp hi).2
  have hi₀' := hgd hi₀
  obtain ⟨w413139, w684822, w660904, e, eqv, he, hM, hD, hP, w050337⟩ :=
    w911097 w403742 w875129 w808183 𝓑 y H q M P j o a₀ a₁ x z i₀ hK w387345 hi₀' w618899 hz w557112 w227239
      (fun i hi => ⟨(w926297 i hi).1, (w926297 i hi).2.1⟩)
  have hconst := w495292 hL (w236986 F K)
  generalize hn : w110500 (w236986 F K) = n at he hD w180350 hconst ⊢
  obtain ⟨pt⟩ : Nonempty (Fin (2 * n ^ 2 + 1) ↪ good) :=
    Function.Embedding.nonempty_of_card_le (by simpa using w180350)
  let p : Fin (2 * n ^ 2 + 1) → F × F := fun m =>
    (z.val (v455516 P j o a₀ a₁ (pt m)), ∑ a : Fin (w236986 F K), (e : F) ^ (a : ℕ) *
      (z.val (v739766 P j o a₀ a₁ i₀) / z.val (v739766 P j o a₀ a₁ (pt m)) *
        z.val (v455516 P j o a₀ (eqv a) (pt m))))
  have hB : 0 ≤ B := (w324144 _).trans ((w926297 i₀ hi₀').2.2.1 a₀)
  have w369842 : Function.Injective (Prod.fst ∘ p) := by
    intro m m' hmm
    by_contra w713276
    have hne' : (pt m : M) ≠ pt m' := fun h => w713276 (pt.injective (Subtype.ext h))
    exact ((w926297 _ (hgd (pt m).2)).2.2.2 _ (hgd (pt m').2)).1 hne' hmm
  obtain ⟨w142759, w099918⟩ : ∃ w142759 : ℕ, w142759 = w236986 F K ^ 2 * n + 2 * w236986 F K + 1 := ⟨_, rfl⟩
  have h1 : (1 : ℝ) ≤ w142759 := by
    rw [w099918]
    exact_mod_cast Nat.le_add_left 1 _
  have hh : ∀ m, ht (p m).1 ≤ w142759 * (1 + B) ∧ ht (p m).2 ≤ w142759 * (1 + B) := by
    intro m
    have hi := hgd (pt m).2
    have hy := w059080 (w236986 F K) n e he B hB
      (z.val (v739766 P j o a₀ a₁ i₀) / z.val (v739766 P j o a₀ a₁ (pt m)))
      (fun a => z.val (v455516 P j o a₀ (eqv a) (pt m))) ((w926297 i₀ hi₀').2.2.2 _ hi).2
      (fun a => (w926297 _ hi).2.2.1 _)
    rw [← w099918] at hy
    refine ⟨?_, hy⟩
    calc ht (p m).1 ≤ B := (w926297 _ hi).2.2.1 a₁
      _ ≤ w142759 * (1 + B) := by nlinarith
  obtain ⟨c, N, hc0, hN, w774704⟩ := w423349 w413139 w684822 w660904 n hM hP hD p w369842
    (fun m => w050337 _ (hgd (pt m).2)) (w142759 * (1 + B)) (by positivity) hh
  refine ⟨C (C c) * w413139, w684822, w660904, w772305.w997115 hM hc0,
    w772305.w077585 hD c, ?_⟩
  have hconst' : ((N * N ^ N * (N * (2 * n * w142759) + 1) : ℕ) : ℝ) ≤ G' (w236986 F K) := by
    rw [w099918]
    exact_mod_cast hconst N hN
  have hdiff : ((N * N ^ N * (N * (2 * n * w142759) + 1) : ℕ) : ℝ) * (1 + B) -
      N * ((N : ℝ) ^ N * (N * (2 * n * (w142759 * (1 + B))) + 1)) = N * (N : ℝ) ^ N * B := by
    push_cast
    ring
  have hpos : 0 ≤ (N : ℝ) * (N : ℝ) ^ N * B := by positivity
  calc v319926 (C (C c) * w413139) ≤ N * ((N : ℝ) ^ N * (N * (2 * n * (w142759 * (1 + B))) + 1)) := w774704
    _ ≤ ((N * N ^ N * (N * (2 * n * w142759) + 1) : ℕ) : ℝ) * (1 + B) := by linarith
    _ ≤ G' (w236986 F K) * (1 + B) := by gcongr

end w387988.w897473
