import P.M23339
import P.M33389

section

open w403962.w732699
namespace w595962

open Matrix MvPolynomial

variable {g q m : ℕ} {C : Type} [AddCommGroup C] {X : v748001 g q C ⊥} {ψ : Fin m →
    w340506 (Fin g) → ℂ}

section
variable {Ω : Matrix (Fin g) (Fin g) ℂ}

private noncomputable def w935886 (F G : w340506 (Fin g) → ℂ) (x : w340506 (Fin g)) : ℂ :=
  F ((2 : ℝ)⁻¹ • x) * G ((2 : ℝ)⁻¹ • x) ^ 3

private theorem w471292 (F G : w340506 (Fin g) → ℂ) (w : w340506 (Fin g)) :
    w360844 1 ((2 : ℝ) • w) (w935886 F G) = w935886 (w360844 1 w F)
      (w360844 1 w G) := by
  funext x
  have e : w244397 ((1 : ℝ) * w040172 ((2 : ℝ) • w) x) = w244397 ((1 : ℝ) * w040172 w
    ((2 : ℝ)⁻¹ • x)) ^ 4 := by
    rw [w244397, w244397, ← Complex.exp_nat_mul, w478646, w844390]
    congr 1
    push_cast
    ring
  simp only [w360844, w935886, e, smul_add, inv_smul_smul₀ (two_ne_zero' ℝ)]
  ring

private theorem w346772 (a b : ℂ) (F G : w340506 (Fin g) → ℂ) :
    w935886 (a • F) (b • G) = (a * b ^ 3) • w935886 F G := by
  funext x
  simp only [w935886, Pi.smul_apply, smul_eq_mul]
  ring

private theorem w627837 {F : w340506 (Fin g) → ℂ} (hF : w547856 Ω 1 F) :
    w547856 Ω (1 / 4) fun x => F ((2 : ℝ)⁻¹ • x) := by
  obtain ⟨f, hf, val⟩ := hF
  refine ⟨fun z => f ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • z), by fun_prop, fun x => ?_⟩
  simp only [val, Prod.smul_fst, w985513, w731808, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  congr 2
  push_cast
  ring

private theorem w772980 {k k' : ℝ} {F G : w340506 (Fin g) → ℂ} (hF : w547856 Ω k F)
    (hG : w547856 Ω k' G) :
    w547856 Ω (k + k') (F * G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨f', hf', e'⟩ := hG
  refine ⟨f * f', hf.mul hf', fun a => ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, e, e', Complex.ofReal_add, add_mul, w928827]
  ring

private theorem w682351 (h : w021954 Ω) (p u : w340506 (Fin g)) :
    w547856 Ω 1 (w935886 (w360844 1 p (w498431 Ω))
    (w360844 1 u (w498431 Ω))) ∧
    w935886 (w360844 1 p (w498431 Ω)) (w360844 1 u (w498431 Ω)) ≠ 0 := by
  have w499379 (t) := w627837 (h.w515119.w360844 h t)
  have ne (t) : (fun x => w360844 1 t (w498431 Ω) ((2 : ℝ)⁻¹ • x)) ≠ 0 :=
    fun z => h.w071314 (funext fun y => by
    have := congrFun z ((2 : ℝ) • (y - t))
    rw [inv_smul_smul₀ two_ne_zero, w360844, sub_add_cancel] at this
    exact (mul_eq_zero.1 this).resolve_left (w232323 _))
  have h₂ := w772980 (w499379 u) (w499379 u)
  have h₃ := w772980 h₂ (w499379 u)
  have e : w935886 (w360844 1 p (w498431 Ω)) (w360844 1 u (w498431 Ω)) = _ *
    (_ * _ * _) := funext fun x =>
    congrArg (w360844 1 p (w498431 Ω) ((2 : ℝ)⁻¹ • x) * ·)
      (pow_three' (w360844 1 u (w498431 Ω) ((2 : ℝ)⁻¹ • x)))
  rw [e]
  exact ⟨by
    simpa only [show (1 / 4 : ℝ) + (1 / 4 + 1 / 4 + 1 / 4) = 1 by norm_num]
      using w772980 (w499379 p) h₃,
    (w499379 p).v930846 h h₃ (ne p) (h₂.v930846 h (w499379 u) ((w499379 u).v930846 h (w499379 u) (ne u)
      (ne u)) (ne u))⟩

private theorem w885400 (h : w021954 Ω) (l)
    (p : w340506 (Fin g)) :
    w360844 1 (w099752 l) (w360844 1 p (w498431 Ω)) =
    (w244397 (2 * w040172 p (w099752 l)) * w244397 (l.1 ⬝ᵥ l.2 : ℤ)) • w360844 1 p
      (w498431 Ω) := by
  have e := w089151 1 p (w099752 l) (w498431 Ω)
  rw [h.w065110, w001789,
    ← w667545] at e
  rw [mul_smul, e, w089151, add_comm p, smul_smul, ← w928827,
    w925503 (w099752 l)]
  congr 2
  push_cast
  ring

private theorem w774635 (h : w021954 Ω) (t : w340506 (Fin g)) :
    w360844 1 t (w498431 Ω) ∈ Submodule.span ℂ (Set.range fun l =>
    w935886 (w360844 1 ((2 : ℝ) • t + (4 : ℝ)⁻¹ • w099752 l) (w498431 Ω))
      (w360844 1 ((4 : ℝ)⁻¹ • w099752 l) (w498431 Ω))) := by
  obtain ⟨w499379, ne⟩ := w682351 h ((3 / 2 : ℝ) • t) ((-1 / 2 : ℝ) • t)
  choose c hc using w783622 (m := 2) h even_two w499379 fun l => by
    rw [Nat.cast_ofNat, w471292, w885400 h,
      w885400 h, w346772, pow_three',
      w478646,
      w478646]
    simp only [← w928827]
    rw [w205253 (t := 0) (2 * (l.1 ⬝ᵥ l.2)) (by push_cast; ring), w922061, one_smul]
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((w929528 (m := 2)).trans_ne (smul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) ne))
  have c₀ : c b ≠ 0 := fun z => hb (by rw [hc, z, zero_smul])
  have e := congrArg (w360844 1 (t - w680086 b)) (hc b)
  rw [w001789, w089151, sub_add_cancel, smul_smul,
    ← inv_smul_eq_iff₀ (mul_ne_zero c₀ (w232323 _)), w377745, w823110] at e
  rw [← e]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun d _ => ?_)
  have w : t - w680086 b + w099752 (w881019 d) = (2 : ℝ) • ((2 : ℝ)⁻¹ • t +
    (4 : ℝ)⁻¹ • w099752 ((2 : ℤ) • w881019 d + (-1 : ℤ) • w881019 b)) := by
    rw [w340534, w896139, w896139,
      w881204]
    push_cast
    module
  rw [w007435, w001789, w001789,
    w089151, w, w471292, w089151,
    w089151, w346772]
  iterate 4 refine Submodule.smul_mem _ _ ?_
  refine Submodule.subset_span ⟨(2 : ℤ) • w881019 d + (-1 : ℤ) • w881019 b, ?_⟩
  beta_reduce
  congr 2 <;> module

end

private theorem w679935 (Q : MvPolynomial (Fin m) ℂ) (x : w340506 (Fin g)) :
    aeval ψ Q x = eval (fun i => ψ i x) Q := by
  induction Q using MvPolynomial.induction_on <;> simp [*]

private theorem v748001.w528823.w922404 (s : X.w528823 ψ) (j : ℕ)
    {t : w340506 (Fin g)}
    (ht : w101243 X.map.ker ((16 : ℝ) • (2 : ℝ) ^ j • t)) :
      (fun x => w360844 1 t (w498431 X.Ω) ((2 : ℝ) ^ j • x)) ∈
      (homogeneousSubmodule (Fin m) ℂ (4 ^ j)).map (aeval ψ).toLinearMap := by
  induction j generalizing t with
  | zero =>
    simp only [pow_zero, one_smul] at ht ⊢
    obtain ⟨c, hc⟩ := s.w739495 ht
    have : (fun x => w360844 1 t (w498431 X.Ω) x) = ∑ i, c i • ψ i := funext fun x => by
      rw [hc, Finset.sum_apply]
      rfl
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ⟨MvPolynomial.X i,
      isHomogeneous_X _ _, aeval_X _ _⟩
  | succ j ih =>
    refine (Submodule.span_le (p := Submodule.comap (LinearMap.funLeft ℂ ℂ fun x =>
      (2 : ℝ) ^ (j + 1) • x)
      ((homogeneousSubmodule (Fin m) ℂ (4 ^ (j + 1))).map (aeval ψ).toLinearMap))).2 ?_
        (w774635 X.w499241 t)
    rintro _ ⟨l, rfl⟩
    have dual : w101243 X.map.ker ((16 : ℝ) • (2 : ℝ) ^ j • (4 : ℝ)⁻¹ • w099752 l) :=
      fun y hy => by
      obtain ⟨l', rfl⟩ := X.integral y hy
      rw [w478646, w478646, w478646,
        w699023]
      generalize l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 = z
      exact ⟨4 * 2 ^ j * z, by push_cast; ring⟩
    obtain ⟨Q, hQ, e⟩ := ih (t := (2 : ℝ) • t + (4 : ℝ)⁻¹ • w099752 l) (by
      rw [smul_add, smul_add, smul_smul _ 2, ← pow_succ]
      exact ht.add dual)
    obtain ⟨R, hR, e'⟩ := ih dual
    refine ⟨Q * R ^ 3, ?_, funext fun x => ?_⟩
    · rw [show 4 ^ (j + 1) = 4 ^ j + 4 ^ j * 3 by ring]
      exact IsHomogeneous.mul hQ (IsHomogeneous.pow hR 3)
    · rw [AlgHom.toLinearMap_apply] at e e' ⊢
      rw [map_mul, map_pow, e, e', LinearMap.funLeft_apply]
      simp only [w935886, smul_smul, pow_succ' (2 : ℝ), inv_mul_cancel_left₀ (two_ne_zero' ℝ)]
      rfl

theorem v748001.w528823.w559776 (s : X.w528823 ψ) (j : ℕ) {F : w340506 (Fin g) →
    ℂ} (w499379 : w547856 X.Ω 1 F)
    (period : ∀ l, X.map l = 0 → w360844 1 ((16 * 2 ^ j) • l) F = F) :
      ∃ Q : MvPolynomial (Fin m) ℂ,
      Q.IsHomogeneous (4 ^ j) ∧ ∀ x, F (2 ^ j • x) = eval (fun i => ψ i x) Q := by
  have cast (x : w340506 (Fin g)) : 2 ^ j • x = (2 : ℝ) ^ j • x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, Nat.cast_ofNat]
  have r₀ : (2 : ℝ) ^ j ≠ 0 := by positivity
  obtain ⟨Y, w976298, -, hY⟩ := X.w666821 (n := 2 ^ j) (by positivity)
  rw [Nat.cast_pow, Nat.cast_ofNat] at hY
  have mem := w348252 _ _ _ _ Y F ⟨w976298 ▸ w499379, fun l hl => by
    have := period _ ((hY l).symm.trans hl)
    rwa [mul_smul, cast, smul_inv_smul₀ r₀] at this⟩
  obtain ⟨Q, hQ, e⟩ :=
    (Submodule.span_le (p := Submodule.comap (LinearMap.funLeft ℂ ℂ fun x => (2 : ℝ) ^ j • x)
    ((homogeneousSubmodule (Fin m) ℂ (4 ^ j)).map (aeval ψ).toLinearMap))).2 (by
      rintro _ ⟨b, rfl⟩
      unfold v748001.v414582
      split_ifs with d
      · rw [w976298]
        refine s.w922404 j fun y hy => ?_
        obtain ⟨n, hn⟩ := d ((2 : ℝ) ^ j • y) ((hY _).trans (by rwa [inv_smul_smul₀ r₀]))
        exact ⟨n, by rw [← hn, smul_comm, w478646, w844390]⟩
      · exact Submodule.zero_mem _) mem
  exact ⟨Q, hQ, fun x => by rw [cast, ← w679935]; exact (congrFun e x).symm⟩

theorem v748001.w528823.w465916 (s : X.w528823 ψ) : ∃ D : Fin m → MvPolynomial (Fin m) ℂ,
    ∀ i, (D i).IsHomogeneous 4 ∧ ∀ x, ψ i (2 • x) = eval (fun i => ψ i x) (D i) := by
  choose D hD using fun i => s.w559776 1 (s.isTheta i).1 fun l hl => by
    rw [mul_smul]
    exact (s.isTheta i).2 _ (by rw [map_nsmul, hl, smul_zero])
  exact ⟨D, hD⟩

end w595962

end

section

open w403962 w403962.w732699
namespace w595962

open Matrix MvPolynomial

variable {g q k m m' d : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C']
    {Γ : Subgroup (RingAut ℂ)}
  {Y : w051455 g q m C Γ} {Y' : w051455 g q m' C' Γ}

private theorem w494566 {Ω : Matrix (Fin g) (Fin g) ℂ} (w976298 : w021954 Ω)
    (β : v892385 (Fin g) 2) (l) :
    w360844 1 (16 • w099752 l) (w360844 1 (w680086 β)
      (w498431 Ω)) = w360844 1 (w680086 β) (w498431 Ω) := by
  funext x
  obtain ⟨w, hw⟩ := w182677 β
  have e : 16 • w099752 l = w099752 ((16 : ℤ) • l) := by
    rw [w896139, ← Nat.cast_smul_eq_nsmul ℝ]
    norm_num
  rw [w360844, e, w060287 w976298, ← w667545,
    ← w928827, ← w928827, ← mul_assoc, ← w928827, ← w478646,
    show (2 : ℝ) • w680086 β = w099752 w from hw,
      w699023]
  refine (congrArg (· * _)
    ((w205253 (128 * (l.1 ⬝ᵥ l.2) + 8 * (w.1 ⬝ᵥ l.2 - w.2 ⬝ᵥ l.1)) ?_).trans
    w922061)).trans
    (one_mul _)
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  ring

theorem w051455.w920197.w400535 {U W : w340506 (Fin g) →ₗ[ℝ] w340506 (Fin g)}
    (h : Y.w920197 Y' U)
    {Ω T : Matrix (Fin g) (Fin g) ℂ} (w976298 : w021954 Ω) (linear : ∀ a,
      w635763 Ω (W a) = T *ᵥ w635763 Y.cover.Ω a)
    (integral : ∀ a, Y.cover.map a = 0 → ∃ l, W a = w099752 l) {j : ℕ}
    (form : ∀ a b, w040172 (U a) (U b) + w040172 (W a) (W b) = 4 ^ j * w040172
      a b) :
    ∃ G, Y.w581457 Y' (4 ^ j) (Y.v076777 Y' U) G := by
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 (w971493 w976298 even_two two_ne_zero 0)
  rw [w944069 w976298] at hβ
  replace hβ : w360844 1 (w680086 β) (w498431 Ω) 0 ≠ 0 := by simpa using hβ
  obtain ⟨T', linear'⟩ := h.linear
  have two : (2 : ℝ) ^ j ≠ 0 := by positivity
  let r : ℝ := ((2 : ℝ) ^ j)⁻¹
  have w628307 (a b) :
    w040172 (r • U a) (r • U b) + w040172 (r • W a)
    (r • W b) = w040172 a b := by
    simp only [w478646, w844390, ← mul_add, form, r]
    rw [show (4 : ℝ) ^ j = 2 ^ j * 2 ^ j by rw [← mul_pow]; norm_num]
    field_simp
  have scale (n : ℕ) (x : w340506 (Fin g)) : r • ((n * 2 ^ j) • x) = n • x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    simp only [r]
    push_cast
    field_simp
  have key (i) : ∃ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous (4 ^ j) ∧ ∀ x,
      Y'.ψ i (r • U (2 ^ j • x)) * w360844 1 (w680086 β) (w498431 Ω)
        (r • W (2 ^ j • x)) = eval (fun i => Y.ψ i x) Q := by
    refine Y.w175774.w559776 j (F := fun x =>
      Y'.ψ i (r • U x) * w360844 1 (w680086 β) (w498431 Ω)
        (r • W x)) ?_ fun l hl => ?_
    · have w499379 := w547856.v227210 (k := 1) Y.cover.w499241 (W := ![Y'.cover.Ω,
        Ω]) (l := fun _ => 1)
        (G := ![Y'.ψ i, w360844 1 (w680086 β) (w498431 Ω)])
          (Fin.forall_fin_two.2 ⟨Y'.cover.w499241, w976298⟩)
        (Fin.forall_fin_two.2 ⟨(Y'.w175774.isTheta i).1,
          w976298.w515119.w360844 w976298 _⟩) ![r • U, r • W] ![r • T', r • T]
        (Fin.forall_fin_two.2 ⟨fun a => by simp [w731808, linear', smul_mulVec],
          fun a => by simp [w731808, linear, smul_mulVec]⟩)
        fun a b => by simpa using w628307 a b
      simpa using w499379
    · funext x
      obtain ⟨l', e⟩ := integral l hl
      have p := congrFun ((Y'.w175774.isTheta i).2 _ (h.kernel l hl)) (r • U x)
      have p' := congrFun (w494566 w976298 β l') (r • W x)
      rw [← p, ← p', w360844, w732699.w360844.eq_1 1 (16 • U l),
        w732699.w360844.eq_1 1 (16 • w099752 l'), ← w628307, map_add, map_add,
        smul_add, smul_add, map_nsmul, map_nsmul,
        scale, scale, e, Complex.ofReal_add, mul_add, w928827]
      ring
  choose Q hQ value using key
  have value' (a i) :
    eval (Y.w817967 a) (Q i) = w360844 1 (w680086 β) (w498431 Ω)
    (W (16 • a)) * Y'.w817967 (U a) i := by
    have := value i (16 • a)
    rw [map_nsmul U, map_nsmul W, ← one_mul (2 ^ j), scale, scale, one_smul, one_smul, map_nsmul U,
      mul_comm] at this
    exact this.symm
  refine ⟨Q, hQ, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 (Y'.w882237 (U 0))
    exact ⟨i, by rw [value', smul_zero, map_zero W]; exact mul_ne_zero hβ hi⟩
  · rintro a a' ⟨b, hb⟩
    obtain ⟨c, hc⟩ := w075864.1 (congrArg Prod.fst hb).symm
    obtain ⟨c', hc'⟩ := w075864.1 (congrArg Prod.snd hb)
    refine ⟨c ^ 4 ^ j * (w360844 1 (w680086 β) (w498431 Ω) (W (16 • b)) * c'),
      fun i => ?_⟩
    rw [show Y.w817967 a = fun i => c * Y.w817967 b i from funext hc,
      w119904 (hQ i),
      value', hc']
    ring

end w595962

end
