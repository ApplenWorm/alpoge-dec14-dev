import P.M35649
import P.M93646
import P.M77392
import P.M02019
import P.M19108
import P.M19918

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace w399838.w909238.w038516
open MvPolynomial Filter Topology Metric K w581521.Z
open w810138.F (w340002)
variable {σ : Type} [Fintype σ] {R : ℕ} {S : (σ → ℂ) → Prop} {b : σ → ℂ}

theorem w640933 (R : ℕ) : {P : MvPolynomial σ ℂ | v071449 R P}.Finite := by
  classical
  exact ((Set.Finite.pi' fun _ : w463224 σ R => w564252.w230733 R).image w855738).subset fun P h => ⟨fun m => P.coeff (w097175 m), fun m => h.2 _, w063568 h.1⟩
theorem w477336 {z : ℂ} (h : w123946 R z) : z ∈ w340002 := let ⟨P, a, _, _, e⟩ := h
  mem_algebraicClosure_iff.2 (IsAlgebraic.extendScalars (algebraMap ℤ ℚ).injective_int ⟨P, a, e⟩)
omit [Fintype σ] in
theorem w491099 (b : σ → ℂ) : b ∈ w249891 b := (zeroLocus_span _).ge fun _ p => p.2
theorem w305471 (h : w671894 R S) (s : S b) : ∀ᶠ y in 𝓝 b, y ∈ w249891 b → S y := by
  obtain ⟨f, e⟩ : ∃ f : v405338.ι ℂ (σ → ℂ) → σ, ∀ y : σ → ℂ, v405338.e (K := ℂ) y = y ∘ f := ⟨Prod.fst, fun _ => funext fun _ => rfl⟩
  replace e : ∀ (y : σ → ℂ) P, ev (K := ℂ) y P = eval y (rename f P) := fun y P => by rw [ev, e, eval_rename]
  have : ∀ᶠ y in 𝓝 b, ∀ P ∈ {P | v071449 R P}, ∀ Q ∈ {P | v071449 R P},
      eval b (rename f P) ≠ eval b (rename f Q) → eval y (rename f P) ≠ eval y (rename f Q) :=
    (eventually_all_finite (w640933 R)).2 fun P _ => (eventually_all_finite (w640933 R)).2 fun Q _ => eventually_imp_distrib_left.2
      fun n => (isOpen_ne_fun (MvPolynomial.continuous_eval _) (MvPolynomial.continuous_eval _)).mem_nhds n
  filter_upwards [this] with y k m
  refine h () b () y (fun P Q p q => ?_) s
  change ev b P = ev b Q ↔ ev y P = ev y Q
  rw [e, e, e, e]
  refine ⟨fun u => sub_eq_zero.1 ((map_sub _ _ _).symm.trans (m _ (Ideal.subset_span ⟨fun i => ?_, (map_sub _ _ _).trans (sub_eq_zero.2 u)⟩))),
    fun u => by_contra fun n => k P p Q q n u⟩
  rw [coeff_sub]
  exact sub_mem (w876644 _ (fun j => w477336 (p.2 j)) i) (w876644 _ (fun j => w477336 (q.2 j)) i)

theorem w673986 : w322647 := fun σ _ R S P Q _ h n => by_contra fun c => n (by
  have : Countable w340002 := ((Algebraic.countable ℚ ℂ).mono fun _ => mem_algebraicClosure_iff.1 : (w340002 : Set ℂ).Countable)
  have d : ∀ (T : MvPolynomial σ ℂ) y, DifferentiableAt ℂ (eval · T) y := fun T y =>
    (AnalyticOnNhd.eval_mvPolynomial T y trivial).differentiableAt
  refine (w361913 (B := {b | S b ∧ eval b Q ≠ 0}) (g := fun b => eval b P / eval b Q) (τ := w249891) (w684624 w340002) fun b m => ?_).mono
    (by rintro z ⟨b, u, v, e⟩; exact ⟨b, ⟨u, v⟩, (eq_div_of_mul_eq v e).symm⟩)
  obtain ⟨s, I, bs⟩ := v921748.w205055 b
  obtain ⟨f, w085608, H⟩ := A.v762676 s σ b I bs
  obtain ⟨β, ⟨w464246, e1⟩, e2, -⟩ := H b (w491099 b) w085608
  have e := e2.self_of_nhds (w491099 b)
  have t : Tendsto β (𝓝 (b ∘ I)) (𝓝 b) := by have := w464246.continuousAt.tendsto; rwa [← e] at this
  have k := w220534 (β := β) (w₀ := b ∘ I) (g := fun b => eval b P / eval b Q) (T := fun b => S b ∧ eval b Q ≠ 0) (by
      filter_upwards [w464246.eventually_analyticAt, e1, t.eventually (w305471 h m.1), t.eventually ((d Q b).continuousAt.eventually_ne m.2)]
        with w a1 a2 a3 w560602 using ⟨a1.differentiableAt, a3 a2.1, w560602⟩)
    (fun y u => by simp only [div_eq_mul_inv]; exact (d P y).mul ((d Q y).inv u.2))
    fun x u v => by_contra fun z => c ⟨x, u, fun t a => (v t a).1, (v 0 (mem_ball_self one_pos)).2, z⟩
  filter_upwards [e2, (show Continuous fun y : σ → ℂ => y ∘ I by fun_prop).continuousAt.eventually k] with y a1 a2 u
  rwa [← a1 (u ▸ w491099 y), ← e] at a2)

theorem w345994 : w176990 := fun σ _ R S P b n h d z x s => by
  classical
  have : w219439 (w407511 b) (Fintype.card σ) 0 := ⟨n⟩
  have := (w673381.v376620 (s := w407511 b) h).comp
  obtain ⟨xs, hx⟩ := w395834 (μ := w463224 σ R) (fun x m => ∏ i, x i ^ (m i).1) s
  have c := w294069 b (v811181 ℂ (w463224 σ R → σ → ℂ))
  obtain ⟨⟨w660904, ⟨a, e⟩, q⟩, -⟩ := v783589.w180934 Unit (w463224 σ R → σ → ℂ) _ (w693945.w641148 b) (w294069 b _) c (fun _ p => (∀ m, S (p.2 m)) ∧
    ∀ c : w463224 σ R → ℂ, (∀ m, eval (p.2 m) (w855738 c) = 0) → ∀ x, S x → eval x (w855738 c) = 0) (w078961 b) () () xs (by simpa only [w759373] using hx)
  have al := v783589.w761550.1 Unit _ _ (w693945.w641148 (w693945.w641148 b)) (w693945.v381367 (w294069 b _)) (w693945.v381367 c) () w660904 (·.elim) q
  rw [w693945.w400815, w693945.w400815] at al
  have := e (fun m => P.coeff (w097175 m))
  rw [w063568 d] at this
  exact this (fun m => z _ (a m) fun j => w060607.w758391 (al (m, j)) (w693945.up le_rfl)) x s

end w399838.w909238.w038516
