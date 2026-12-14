import P.M26529
import P.M64325
import P.M32620
import P.M02356

set_option autoImplicit false
noncomputable section
namespace w056784.w675311
open Matrix Complex MvPolynomial Filter Topology
open w810138 w228282 w810138.w645496.T
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem w980640 {μ κ : Type} {n e : ℕ} (j : Fin n → κ → μ) (β : Fin (n + 1) → κ →₀ ℕ) (h : ∀ l, (β l).degree = e) :
    ∃ F : MvPolynomial (μ ⊕ κ) ℤ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) e ∧
      (∀ (t : μ ⊕ κ → ℂ) (ρ : ℝ), (∀ i, ‖t i‖ ≤ ρ) → ‖aeval t F‖ ≤ (n + 1).factorial * ρ ^ (e * (n + 1))) ∧
      ∀ ρ : μ → ℂ, ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous e ∧ ∀ x, aeval (Sum.elim ρ x) F = eval x P ∧ eval x P =
        (of fun a l => eval (Fin.cons (α := fun _ => κ → ℂ) x (fun a => ρ ∘ j a) a) (monomial (β l) 1)).det := by
  let v : Fin (n + 1) → κ → μ ⊕ κ := Fin.cons Sum.inr fun a => Sum.inl ∘ j a
  have e1 : ∀ t : μ ⊕ κ → ℂ, aeval t (of fun a l => rename (v a) (monomial (β l) (1 : ℤ))).det =
      (of fun a l => eval (t ∘ v a) (monomial (β l) 1)).det := fun t => by
    rw [AlgHom.map_det]
    congr 1
    ext a l
    simp [aeval_rename, aeval_monomial, eval_monomial]
  refine ⟨(of fun a l => rename (v a) (monomial (β l) 1)).det, ?_, fun t ρ ht => ?_, fun ρ => ⟨∑ l : Fin (n + 1), C ((-1) ^ (l : ℕ) *
    (of fun a k => eval (ρ ∘ j a) (monomial (β (l.succAbove k)) 1)).det) * monomial (β l) 1, IsHomogeneous.sum _ _ _
      fun l _ => (isHomogeneous_monomial 1 (h l)).C_mul _, fun x => ?_⟩⟩
  · rw [← det_transpose, det_apply']
    refine IsWeightedHomogeneous.sum _ _ _ fun σ _ => ?_
    convert (IsWeightedHomogeneous.prod Finset.univ _ (Fin.cons e 0) fun a _ => ?_).C_mul (Equiv.Perm.sign σ : ℤ)
    · simp
    · simp [Fin.sum_univ_succ]
    · rw [transpose_apply, of_apply, rename_monomial]
      refine isWeightedHomogeneous_monomial _ _ _ ?_
      rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
      cases a using Fin.cases <;> simp [v, ← h (σ 0), Finsupp.degree_apply, Finsupp.sum]
  · rw [e1, pow_mul]
    refine (det_le (abv := NormedField.toAbsoluteValue ℂ) (x := ρ ^ e) fun a l => ?_).trans_eq (by simp)
    show ‖eval (t ∘ v a) (monomial (β l) 1)‖ ≤ _
    rw [eval_monomial, one_mul, Finsupp.prod, norm_prod, ← h l, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (norm_pow _ _).trans_le
      (pow_le_pow_left₀ (norm_nonneg _) (ht _) _)
  · refine (and_iff_right_of_imp fun h => ?_).2 ?_
    · rw [h, e1]
      congr 1
      ext a l
      cases a using Fin.cases <;> rfl
    · rw [det_succ_row_zero, map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [map_mul, eval_C, mul_right_comm]; rfl

theorem w063158 (c1 : w230523.v739701) {M n e d η R : ℕ} {V : Set (w300491 (g + r))} (hV : w299695.w981314 (w982834 g r) (w228282.co M) Set.univ e V)
    {p : Fin n → w300491 (g + r)} (hp : ∀ j, p j ∈ V) (h0 : ∀ k ≤ e, ∀ P : MvPolynomial (w247873 g r M) ℂ, P.IsHomogeneous k →
      (∀ j, eval (w228282.co M (p j)) P = 0) → ∀ T ∈ V, eval (w228282.co M T) P = 0)
    (ar : ∀ j, ∃ (k : w645496.w870640) (s : ℂ), (FiniteDimensional ℚ k ∧ Module.finrank ℚ k ≤ d) ∧ s ≠ 0 ∧ ∀ i, s * w228282.co M (p j) i ∈ k ∧
      IsIntegral ℤ (s * w228282.co M (p j) i) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (s * w228282.co M (p j) i)‖ ≤ Real.exp η)
    (b : n * Fintype.card (w247873 g r M) * (η + 1) + (d ^ n + ((n + 1).factorial + e * (n + 1))) ≤ R) :
    ∃ μ ≤ R, ∃ (ρ : Fin μ → ℂ) (𝒢 : Set (MvPolynomial (Fin μ ⊕ w247873 g r M) ℤ)), w294455 R 𝒢 ∧ w574571 ρ R R ∧
      V = v996760 (w982834 g r) (w228282.co M) 𝒢 ρ := by
  choose k s w456038 s0 w475049 using ar
  obtain ⟨𝒢, g1, g2⟩ := hV
  obtain ⟨μ, hμ, ⟨E⟩⟩ : ∃ μ, μ = n * Fintype.card (w247873 g r M) ∧ Nonempty (Fin n × w247873 g r M ≃ Fin μ) :=
    ⟨_, rfl, ⟨Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin])⟩⟩
  rw [← hμ, mul_add_one] at b
  let ρ : Fin μ → ℂ := fun i => s (E.symm i).1 * w228282.co M (p (E.symm i).1) (E.symm i).2
  refine ⟨μ, by omega, ρ, {F | w294455 R {F} ∧ ∀ T ∈ V, aeval (Sum.elim ρ (w228282.co M T)) F = 0}, fun F h => h.1 F rfl, ?_,
    Set.Subset.antisymm (fun T h => ⟨(g2.le h).1, fun F a => a.2 T h⟩) fun T h => g2.ge ⟨h.1, fun P a => by_contra fun x => ?_⟩⟩
  · obtain ⟨a1, a2⟩ := v281426 k w456038 Finset.univ
    have m : ∀ i, ρ i ∈ Finset.univ.sup k := fun i => Finset.le_sup (f := k) (Finset.mem_univ _) (w475049 _ _).1
    generalize Finset.univ.sup k = K at a1 a2 m
    have : NumberField K := {}
    rw [Finset.card_fin] at a2
    refine ⟨K, this, fun i => ⟨_, m i⟩, by omega, fun _ => rfl, (div_le_iff₀ (Nat.cast_pos.2 Module.finrank_pos)).2
      ((Finset.sum_le_card_nsmul _ _ _ fun i _ => w161048 (η := η) ((isIntegral_algHom_iff K.val.toRingHom.toIntAlgHom
        Subtype.val_injective).1 (w475049 _ _).2.1) η.cast_nonneg fun φ => ?_).trans ?_)⟩
    · obtain ⟨σ, hσ⟩ := w230523.w281285 c1 K φ.toRatAlgHom
      exact (congrArg _ (hσ _).symm).trans_le ((w475049 _ _).2.2 σ)
    · rw [Finset.card_fin, nsmul_eq_mul, mul_left_comm, mul_comm]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega)) (Nat.cast_nonneg _)
  obtain ⟨⟨m, m1, w066881⟩, -⟩ := g1 P a
  obtain ⟨c, j, β, a1, a2, a3, w560602⟩ := v015178 (fun j => s j • w228282.co M (p j)) _ w066881 (fun j => by
    rw [w479638 w066881, (g2.le (hp j)).2 P a, mul_zero]) x
  obtain ⟨F, f1, f2, w207706⟩ := w980640 (fun a i => E (j a, i)) β a2
  obtain ⟨P', w207706, w816711⟩ := w207706 ρ
  have e : (fun a => ρ ∘ fun i => E (j a, i)) = (fun j => s j • w228282.co M (p j)) ∘ j := by ext; simp [ρ]
  rw [e] at w816711
  rw [Fintype.card_fin] at a1
  refine w560602 ((w816711 _).2.symm.trans ((w816711 _).1.symm.trans (h.2 F ⟨?_, fun T' h' => (w816711 _).1.trans (h0 m m1 P' w207706 (fun i =>
    (mul_eq_zero.1 ((w479638 w207706 _ _).symm.trans ((w816711 _).2.trans (a3 i)))).resolve_left (pow_ne_zero _ (s0 i))) T' h')⟩)))
  rintro _ rfl
  have := Nat.factorial_le (Nat.succ_le_succ a1)
  have := Nat.mul_le_mul m1 (Nat.succ_le_succ a1)
  exact ⟨fun t y w223984 y2 => (f2 t y y2).trans (mul_le_mul (w299695.w651855 (Nat.cast_le.2 (by
    simp only [Nat.succ_eq_add_one] at *; omega))).le (pow_le_pow_right₀ w223984 (by
    simp only [Nat.succ_eq_add_one] at *; omega)) (by positivity) (by positivity)), m, f1⟩

theorem w082701 (fx : w299695.w409063) (f : w645496.Frame) (G : w486896) (l : w326116) (fb : w920562) (w209527 : w299695.w346314) (ms : w030776) (al : w824166 6)
    (go : w638137) (cn : w804152) (dg : w933264) : w686870 := by
  intro g M lv r R w785716 𝔥 T h sz
  have lo : ∀ k ≤ 8, v080436 k g M := fun k e => ⟨lv.1, (Nat.factorial_dvd_factorial (w299695.w848451 e _)).trans lv.2⟩
  have w568345 := lo 6 (by norm_num)
  have w656176 := go g M w568345
  have A := w656176.pure.1.1.mono w785716.1
  have w841755 := fb.w860498 g r M _ _ w656176.good
  obtain ⟨hR, hκ⟩ := w299695.w389216 A
  have hr := (Nat.le_add_left r g).trans w785716.2
  have w669257 := w299695.w633640 0 R
  have w349351 : Fintype.card (w247873 g r M) ≤ w299695.E 1 R := by
    rw [Fintype.card_prod, Fintype.card_option, show Fintype.card (w529675 g M) = M ^ (2 * g) by simp [two_mul]]
    refine (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Fintype.card_subtype_le _) 1)).trans (w299695.w938564 hR ?_)
    simp only [Fintype.card_prod, Fintype.card_fin]
    have := A.le.2
    repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775
  obtain ⟨e, e1, cut⟩ : ∃ e ≤ w299695.E 33 R, w299695.w981314 (w982834 g r) (w228282.co M) Set.univ e (w059429 (w457624 g r M) (w228282.v460018 𝔥 T)) := by
    obtain ⟨_, w457948⟩ := (fb.w409611 g r M _ _ w656176.good).1
    obtain ⟨D, ε, d1, d2⟩ := v542856.w775107 l.w556812 w841755 w457948
    have n1 : D.n ≤ w299695.E 1 R := (Fintype.card_fin _).ge.trans ((Fintype.card_congr ε).trans_le w349351)
    have sp : D.w060384 (w059429 (w457624 g r M) (w228282.v460018 𝔥 T)) := ⟨𝔥, T, h, LieSubalgebra.lieSpan_le.2 (by
      rintro _ ⟨S, rfl, rfl⟩; simp), rfl⟩
    obtain ⟨𝒢, g1, g2⟩ := w056784.A.w145985 fx D.model ((al g M w568345 r ⊥ D).1.sub _ sp).1 (ω := w299695.E 32 R)
      (w299695.v791119 (k := 31) hR (by rw [Fintype.card_fin]; have := w299695.up (k := 31) n1; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775)) fun c => ((dg g M (lo 7 (by norm_num)) r ⊥ D _
        ⟨⟨w299695.w718892 1 w785716.1, w299695.w718892 1 w785716.2⟩, n1, fun i => (d1 i).trans_le (le_trans (by norm_num) (hR.E 1)), bot_le⟩ R).2 _ sp
        ⟨𝔥, T, h, sz, rfl⟩ c).imp fun P ⟨a, ⟨⟨k, w456038, w475049⟩, b⟩, d⟩ => ⟨a, ⟨⟨k, w456038.trans (w299695.v791119 (k := 31) hR (by
          have := (w299695.w579519 30 1 R).le; have := w299695.up (k := 31) w669257; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775)), w475049⟩, b⟩, d⟩
    refine ⟨_, ?_, rename ε '' 𝒢, Set.forall_mem_image.2 fun P a => ⟨(g1 P a).1.imp fun k b =>
      ⟨b.1, b.2.rename_isHomogeneous⟩, fun _ => trivial⟩, g2.trans ?_⟩
    · exact w299695.v791119 (k := 32) hR (by rw [w056784.A.w219224, Fintype.card_fin]; have := le_refl (w299695.E 32 R); have := w299695.up (k := 32) n1; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775)
    · simp only [Set.forall_mem_image, eval_rename, Function.comp_def, ← d2]
      rfl
  obtain ⟨c, -, -, -, c0, hcR, -, red, -⟩ := w299695.w222199 A
  obtain ⟨a, a1, ms⟩ := ms g r c c0 R hR hκ hr hcR
  have a2 : (R + 2) ^ a ≤ w299695.E 11 R := w299695.v791119 (k := 10) hR (by have := w299695.up (k := 10) w669257; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775)
  have w942729 : ∀ {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {N N' : ℕ}, w591806 U N → N ≤ N' → w591806 U N' := fun h e =>
    h.trans (Submodule.span_mono fun A ⟨x, B, y, z⟩ => ⟨x, B, fun i j => (y i j).trans (Nat.cast_le.2 e), z⟩)
  have mv : ∀ (𝔨 : Lie (g + r)) T, w228282.w668408 𝔨 T → w117227 𝔨 R → ∃ γ 𝔩, w419489 γ ∧ w869835 c (v089970 γ.1 T) ∧ w117227 𝔩 R ∧
      w228282.w668408 𝔩 (v089970 γ.1 T) ∧ v089970 γ.1 '' w228282.v460018 𝔨 T = w228282.v460018 𝔩 (v089970 γ.1 T) := fun 𝔨 T h sz => by
    obtain ⟨γ, i, m⟩ := (l.w176739 g r).2.2.2.2.2.2 c red T h.1
    obtain ⟨𝔩, w391106⟩ := w648601 G γ 𝔨
    obtain ⟨t1, -, t2⟩ := w120770 G l i w391106
    exact ⟨γ, 𝔩, i, m, t1 _ sz, (t2 T h.1).2.1 h, (t2 T h.1).2.2.1⟩
  obtain ⟨T₁, h₁, hx⟩ : ∃ T₁, w228282.w668408 𝔥 T₁ ∧ ∀ γ, w419489 γ → w869835 c (v089970 γ.1 T₁) → ∀ i j,
      |w040329 (v918804 (v089970 γ.1 T₁)) i j| ≤ w299695.E 33 R := by
    obtain ⟨γ, 𝔩, i, m, s, x, y⟩ := mv 𝔥 T h sz
    obtain ⟨q, v₀, s₀, w431854, -, -, u1, -, -, w391106, -, w780697, w991243, -⟩ := ms 𝔩 _ R m (x.w831843 l) s
    obtain ⟨-, d1, d2⟩ := w229576 f l ((u1.map _).smul _) w391106 (w780697 x) x
    obtain ⟨τ, v, S, -, z, z'⟩ := d1 _ x
    have w504903 : ∀ (τ : w300491 g) (v : w772616 g r ℝ) s, v918804 (v749107 τ v s) = τ := fun _ _ _ => by ext; simp [v918804, v749107]
    obtain ⟨τ₁, w247127, w187560⟩ := v929462 f c0 (hR.E 11) (w299695.w718892 11 hκ) (w299695.w003310 11 hcR) z.1 (w504903 τ _ _ ▸ z' ▸ m.2.1)
      fun A hA => Submodule.span_mono (by
        rintro A ⟨x, B, y, z⟩
        exact ⟨x, B, z.symm, fun i j => by exact_mod_cast y i j⟩) (w942729 w991243 a2 hA)
    obtain ⟨T₁, w802905, w538570⟩ := y.ge (x.w784722.2 (d2 τ₁ 0 0 isSymm_zero ⟨w247127, zero_mem _, zero_mem _⟩))
    refine ⟨T₁, h.w784722.1 w802905, fun δ i' m' => ?_⟩
    obtain ⟨P, hP⟩ := (l.w051665 g r).2.1
    have w399631 := (hP _).1 (P.mul_mem ((hP _).2 i') ((hP _).2 (w208700 l i)))
    obtain ⟨-, γ₀, b, c, -, e⟩ := (l.w051665 g r).2.2.1 _ w399631
    have := (w672237 f l.w176739 (w077119 l.w051665 w399631 e) e (w893910 G l i w802905.1)).2.1
    rw [← w963817 G l i w399631 w802905.1, inv_mul_cancel_right, w538570, w504903] at this
    rw [w299695.w579519] at w187560
    exact fun a b => w299695.w956890 (this ▸ w187560 γ₀ (this ▸ m'.2.1) a b)
  obtain ⟨γ, 𝔩, i, m, s, x, y⟩ := mv 𝔥 T₁ h₁ sz
  obtain ⟨q, v₀, s₀, w431854, q0, w087246, u1, v1, v2, w391106, -, w780697, w991243, u4, w801816⟩ := ms 𝔩 _ R m (x.w831843 l) s
  replace a2 := w299695.up (k := 33) a2
  obtain ⟨n, q', n1, w570428, w074350, p, p1, p2⟩ := w623496 f fb.hB1 w209527 G l cn w568345 ⟨w299695.w718892 33 w785716.1, w299695.w718892 33 w785716.2⟩
    (A.mono (w299695.w633640 33 R)) w841755 q0 (w087246.trans a2) u1 (fun i j => (v1 i j).trans (by exact_mod_cast a2))
    (fun i j => (v2 i j).trans (by exact_mod_cast a2)) w391106 (w780697 x) (w942729 w991243 a2) (w942729 u4 a2) (w942729 w801816 a2) x (hx γ i m)
  rw [w299695.w579519] at n1 w074350 p1
  choose p' w802905 w538570 using fun j => y.ge (x.w784722.2 (p1 j).1)
  rw [h.w898133 h₁] at w802905 y
  have w430843 := (go g (M * (2 * q')) ⟨Nat.mul_pos lv.1 (by omega), w568345.2.mul_right _⟩).pure
  have w809400 : w299695.E 95 (M * (2 * q')) ≤ w299695.E 146 R := (w299695.w689939 95 (w299695.v791119 (k := 50) hR (by
    have := w299695.w718892 50 A.le.1; have := w299695.up (k := 50) w074350; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775))).trans_eq (w299695.w579519 95 51 R)
  refine w063158 w645496.w926195.w821773 cut (fun j => w884074 _ (w802905 j)) (fun k w456038 P hP H => ?_) (fun j => w234236.v754230 f fb.hB1
    (w430843.1.1.mono w809400) (w430843.2.mono w809400) ?_) (w299695.v791119 (k := 179) hR (by
      have := w299695.up (k := 179) n1; have := w299695.up (k := 179) w349351; have := w299695.up (k := 179) e1; have := w299695.up (k := 179) (w299695.w579519 9 146 R).le; have := w299695.up (k := 179) (w299695.w579519 17 146 R).le; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775))
  · rintro _ ⟨δ, hδ, T', h', rfl⟩
    obtain ⟨P', r1, r2⟩ := w634281 w841755 i hP
    obtain ⟨t, -, ht⟩ := ((w841755.mem δ).1 hδ).2 T' h'.1
    rw [ht, w479638 hP, (r2 T' h'.1 (w893910 G l i h'.1)).1 (p2 k (w456038.trans e1) P' r1 (fun j => w538570 j ▸
      (r2 _ (w802905 j).1 (w893910 G l i (w802905 j).1)).2 (H j)) _ (x.w784722.1 (y.le ⟨_, h', rfl⟩))), mul_zero]
  · have := (p1 j).2.v089970 f l.w051665 l.w176739 (w208700 l i)
    rw [← w538570, w303234 G l i (w802905 j).1] at this
    exact ⟨this.1, this.2.1.imp fun t a => ⟨a.1, a.2.1, a.2.2.trans (Nat.cast_le.2 (w299695.w848451 (by norm_num) R))⟩,
      this.2.2⟩

end w056784.w675311
