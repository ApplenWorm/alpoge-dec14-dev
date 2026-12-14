import P.M68431
import P.M72377
import P.M26175
import P.M79824
import P.M73137

namespace w892023.J

open Matrix w217432 w239205 w239205.T w123946 w242173.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ} {M : w870640}
  {e : w340002 →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (V (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))}
namespace w672824

open w242173.K.w561525
open w521204 (w803498 v381367 w757262 w151758 w582664 w937746)
variable {j : V (Fin g) →+ A} {φ : w217432.v050344 (e '' M) →* Module.End ℤ A} {τ : RingAut ℂ}
  {a a' a'' b b' : V (Fin g)} {n : ℕ}

variable (j φ) in
def w988684 (σ : RingAut ℂ) (a a' : V (Fin g)) : Prop :=
  ∃ h : σ ∈ w217432.v050344 (e '' M), φ ⟨σ, h⟩ (j a) = j a'

theorem v817048 (hσ : ∀ z ∈ M, σ (e z) = e z) : σ ∈ w217432.v050344 (e '' M) := by
  rintro _ ⟨z, hz, rfl⟩
  exact hσ z hz

theorem v308409 (s : w217432.v050344 (e '' M)) (y : A) : φ s (φ s⁻¹ y) = y := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

theorem inj (s : w217432.v050344 (e '' M)) : Function.Injective (φ s) :=
  Function.LeftInverse.injective (g := φ s⁻¹) fun y => by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem w666731 (h : w950745 Ω j φ) (hσ : ∀ z ∈ M, σ (e z) = e z) (a : V (Fin g)) :
    (∃ a', w988684 j φ σ a a') ∧ ∃ a', w988684 j φ σ a' a :=
  ⟨(h.mem ⟨σ, v817048 hσ⟩ a).imp fun _ k => ⟨_, k.symm⟩,
    (h.mem (⟨σ, v817048 hσ⟩ : w217432.v050344 _)⁻¹ a).imp fun _ k => ⟨v817048 hσ, (congrArg _ k).trans (v308409 _ _)⟩⟩

theorem w738016 (_ : ∀ z ∈ M, σ (e z) = e z) (k : w988684 j φ σ a a') (n : ℕ) :
    j (n • a) = 0 ↔ j (n • a') = 0 := by
  rw [map_nsmul, map_nsmul, ← k.2, ← map_nsmul (φ _), map_eq_zero_iff _ (inj _)]

theorem w674439 (h : w988684 j φ σ a a') (k : w988684 j φ τ a' a'') : w988684 j φ (τ * σ) a a'' :=
  ⟨mul_mem k.1 h.1, by
    rw [← k.2, ← h.2, ← Module.End.mul_apply, ← map_mul]
    rfl⟩

theorem w952067 (a : V (Fin g)) : w988684 j φ 1 a a := ⟨one_mem _, LinearMap.congr_fun φ.map_one _⟩

theorem w197710 (h : w988684 j φ σ a a') (k : w988684 j φ σ a a'') : a' - a'' ∈ j.ker := by
  rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
  exact h.2.symm.trans k.2

theorem w306542 (h : w950745 Ω j φ) (hn : n ≠ 0) (ha : j (n • a) = 0) : ∃ S : Finset w340002,
    ∀ σ τ : RingAut ℂ, (∀ z ∈ M, σ (e z) = e z) → (∀ z ∈ M, τ (e z) = e z) →
      (∀ z ∈ S, σ (e z) = τ (e z)) → ∀ a', w988684 j φ σ a a' → w988684 j φ τ a a' := by
  obtain ⟨S, hS⟩ := h.tor n (j a) hn (map_nsmul j n a ▸ ha)
  refine ⟨S, fun σ τ hσ hτ q a' m => ⟨v817048 hτ, ?_⟩⟩
  have := hS ((⟨σ, v817048 hσ⟩ : w217432.v050344 _)⁻¹ * ⟨τ, v817048 hτ⟩) fun z hz => σ.symm_apply_eq.2 (q z hz).symm
  rw [← m.2, ← v308409 ⟨σ, v817048 hσ⟩ (φ _ (j a)), ← Module.End.mul_apply (φ _⁻¹), ← map_mul, this]

open w987175 (w534684 w814679) in
theorem conj (h : w950745 Ω j φ) (hσ : ∀ z ∈ M, σ (e z) = e z) :
    ∃ (A : LinearMap.BilinForm ℝ (V (Fin g))) (F : V (Fin g) → ℂ),
      (∀ a ∈ j.ker, ∀ b ∈ j.ker, ∃ n : ℤ, A a b = n) ∧
      ((∀ a b, A a b = 16 * sym a b) → w750543 Ω 1 F ∧ ∀ l ∈ j.ker, v159054 1 (16 • l) F = F) ∧
      ∀ n : ℕ, n ≠ 0 → ∃ (U : V (Fin g) →ₗ[ℝ] V (Fin g)) (d : ℂ), ∀ a, j (n • a) = 0 →
        w988684 j φ σ a (U a) ∧ σ (w385834 Ω (4 • a)) = d * F (4 • U a) ∧
          ∀ b, j (n • b) = 0 → σ (ex (16 * sym a b)) = ex (A (U a) (U b)) := by
  classical
  obtain ⟨P, hP⟩ := h.sg.w867373
  obtain ⟨m, m0, hm⟩ := h.ker.2
  let Λ : AddSubgroup (Fin g → ℂ) := j.ker.map P.toLinearEquiv.toLinearMap.toAddMonoidHom
  have lt : v885827 Λ := by
    refine ⟨discreteTopology_iff_isOpen_singleton_zero.2 ?_, eq_top_iff.2 fun z _ => ?_⟩
    · convert (Metric.isOpen_ball (x := 0) (ε := 1)).preimage
        (P.symm.continuous.comp (continuous_subtype_val (p := (· ∈ Λ)))) using 1
      ext ⟨_, a, ha, rfl⟩
      obtain ⟨l, rfl⟩ := w987175.w803498 (h.ker.1 ha)
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Function.comp_apply, mem_ball_zero_iff,
        Subtype.ext_iff]
      change P (w502884 l) = 0 ↔ ‖P.symm (P (w502884 l))‖ < 1
      rw [P.symm_apply_apply, map_eq_zero_iff P P.injective]
      refine ⟨fun e => by simp [e], fun e => ?_⟩
      have k : ∀ x : ℤ, ‖(x : ℝ)‖ < 1 → (x : ℝ) = 0 := fun x hx => by
        rw [Real.norm_eq_abs] at hx
        exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast hx)
      exact Prod.ext (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans_lt e))
        (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans_lt e))
    · obtain ⟨a, rfl⟩ := P.surjective z
      rw [← (v381367 g).sum_repr a, map_sum]
      refine sum_mem fun i _ => ?_
      rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 m0 : (m : ℝ) ≠ 0) (v381367 g i), map_smul, map_smul,
        Nat.cast_smul_eq_nsmul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, hm _ (w757262 i), rfl⟩))
  let G : AddSubgroup ((Fin g → ℂ) × V (Fin g)) :=
    ((φ ⟨σ, v817048 hσ⟩).toAddMonoidHom.comp (j.comp (AddMonoidHom.snd _ _))).eqLocus
      (j.comp (P.symm.toLinearEquiv.toLinearMap.toAddMonoidHom.comp (AddMonoidHom.fst _ _)))
  have w544947 {z a} : (z, a) ∈ G ↔ φ ⟨σ, v817048 hσ⟩ (j a) = j (P.symm z) := Iff.rfl
  have cg : w217210 Ω σ Λ j.ker G := ⟨h.sg, lt, h.ker,
    fun z => (w666731 h hσ (P.symm z)).2.imp fun _ k => k.2,
    fun a => (w666731 h hσ a).1.elim fun a' k => ⟨P a', w544947.2 (by rw [P.symm_apply_apply, k.2])⟩,
    fun z => by
      rw [w544947, map_zero, map_zero]
      exact ⟨fun k => ⟨_, k.symm, P.apply_symm_apply z⟩, by
        rintro ⟨l, hl, rfl⟩
        exact (hl.symm.trans (congrArg j (P.symm_apply_apply l).symm))⟩,
    fun a => by rw [w544947, map_zero, map_zero, map_eq_zero_iff _ (inj _)]; rfl,
    fun x => (h.w499379 ⟨σ, v817048 hσ⟩ x).imp fun q k => k.mono fun z k => ⟨k.1, fun a c =>
      k.2 a _ c (hP ▸ P.apply_symm_apply z)⟩⟩
  obtain ⟨H, ϑ, w589363, w087246, w105579, w358612⟩ := cg.w098123
  let η : V (Fin g) → ℂ := fun a => Complex.exp (-(Real.pi / 2) * v229546 H (P a) (P a))
  have w627172 := differentiable_pi.1 w589363.diff
  let A : LinearMap.BilinForm ℝ (V (Fin g)) := LinearMap.mk₂ ℝ (fun a b => (v229546 H (P a) (P b)).im)
    (fun _ _ _ => by simp [v229546, mulVec_add]) (fun _ _ _ => by simp [v229546, mulVec_smul])
    (fun _ _ _ => by simp [v229546]) fun _ _ _ => by simp [v229546]
  have pe' : ∀ l, j l = 0 → ∀ a, η (a + l) • ϑ (P (a + l)) = ex (A a l) • η a • ϑ (P a) :=
    fun l hl a => by
      simp only [η, map_add, w087246 (P l) ⟨l, hl, rfl⟩, smul_smul, ex]
      congr 1
      rw [← Complex.exp_add, ← Complex.exp_add, w534684, w814679 w589363.w735293 (P a) (P l)]
      congr 1
      have := Complex.sub_conj (v229546 H (P a) (P l))
      push_cast at this
      change _ = _ * ((v229546 H (P a) (P l)).im : ℂ) + _
      linear_combination (Real.pi / 2 : ℂ) * this
  have t0 : ϑ ≠ 0 := fun z => by
    obtain ⟨c, hc⟩ := w105579 0 0 G.zero_mem
    exact (w993465 h.sg).ne 0 (funext fun b => by simpa [z] using congrFun hc b)
  refine ⟨A, fun a => η ((4⁻¹ : ℝ) • a) * ϑ (P ((4⁻¹ : ℝ) • a)) 0, fun a ha b hb =>
    (w292459.v585129 w589363 lt t0).2.1 _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩,
    fun k => ⟨?_, fun l hl => funext fun a => ?_⟩, fun n n0 => ?_⟩
  · obtain ⟨f, f1, f2⟩ := w987175.w499379 h.sg w589363.w735293 fun a b => hP ▸ k a b
    refine ⟨fun z => Complex.exp (-(Real.pi / 32) * f z) * ϑ ((4⁻¹ : ℂ) • z) 0,
      ((f1.const_mul _).cexp).mul ((w627172 0).comp (by fun_prop)), fun a => ?_⟩
    have e : P ((4⁻¹ : ℝ) • a) = (4⁻¹ : ℂ) • w443008 Ω a := by
      rw [map_smul, hP, ← Complex.coe_smul]
      norm_num
    simp only [η, e, f2, ex, ← mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [v229546, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    simp
    ring
  · have e := congrFun (pe' (4 • l) (by rw [map_nsmul, show j l = 0 from hl, smul_zero])
      ((4⁻¹ : ℝ) • a)) 0
    rw [v159054, show (4⁻¹ : ℝ) • (a + 16 • l) = (4⁻¹ : ℝ) • a + 4 • l by module]
    simp only [Pi.smul_apply, smul_eq_mul] at e
    rw [e, ← mul_assoc, ← w561525.w958366, k, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ,
      w561525.w370283, w561525.w370283, w561525.w542873, w561525.w129431 l]
    push_cast
    rw [show _ + _ = (0 : ℂ) by ring, w561525.w287139, one_mul]
  · obtain ⟨U, d, hU⟩ := w358612 n n0
    refine ⟨P.symm.toLinearEquiv.toLinearMap ∘ₗ U, d, fun a ha => ?_⟩
    obtain ⟨u1, w780697, w991243⟩ := hU a ha
    have p (x) : P ((P.symm.toLinearEquiv.toLinearMap ∘ₗ U) x) = U x := P.apply_symm_apply _
    refine ⟨⟨v817048 hσ, u1⟩, ?_, fun b hb => (w991243 b hb).trans (by rw [← p a, ← p b]; rfl)⟩
    beta_reduce
    rw [show ∀ x : V (Fin g), (4⁻¹ : ℝ) • 4 • x = x from fun x => by module]
    simp only [η, p]
    refine Eq.trans (congrArg σ ?_) ((congrFun w780697 0).trans (mul_assoc _ _ _))
    have : v749107 (0 : w529675 (Fin g) 4) = 0 := by ext <;> simp [v749107]
    rw [w242173.K.v821038, this, w561525.w540329, Nat.cast_smul_eq_nsmul]

variable (j) in
def Int (B : LinearMap.BilinForm ℝ (V (Fin g))) : Prop :=
  ∀ a ∈ j.ker, ∀ b ∈ j.ker, ∃ n : ℤ, B a b = n

variable (j φ) in
def w682678 (B : LinearMap.BilinForm ℝ (V (Fin g))) (σ : RingAut ℂ) : Prop :=
  ∀ (n : ℕ) a b a' b', n ≠ 0 → j (n • a) = 0 → j (n • b) = 0 → w988684 j φ σ a a' → w988684 j φ σ b b' →
    σ (ex (16 * sym a b) ^ (2 * n)) = ex (B a' b') ^ (2 * n)

variable {B B' : LinearMap.BilinForm ℝ (V (Fin g))}

theorem w017650 (hσ : ∀ z ∈ M, σ (e z) = e z) (hB : Int j B) (h : ∀ n : ℕ, n ≠ 0 →
    ∃ U : V (Fin g) →ₗ[ℝ] V (Fin g), ∀ a, j (n • a) = 0 → w988684 j φ σ a (U a) ∧
      ∀ b, j (n • b) = 0 → σ (ex (16 * sym a b)) = ex (B (U a) (U b))) : w682678 j φ B σ := by
  intro n a b a' b' n0 ha hb m m'
  obtain ⟨U, hU⟩ := h n n0
  obtain ⟨x, hx⟩ := hB _ (w197710 m (hU a ha).1) _ ((w738016 hσ m' n).1 hb)
  obtain ⟨y, hy⟩ := hB _ ((w738016 hσ (hU a ha).1 n).1 ha) _ (w197710 m' (hU b hb).1)
  rw [map_pow, (hU a ha).2 b hb, ← w381542, ← w381542]
  simp only [map_nsmul, map_sub, LinearMap.sub_apply, LinearMap.smul_apply, smul_sub] at hx hy
  simp only [nsmul_eq_mul] at hx hy
  refine (w001669 (x + y) ?_).symm
  have : ((n * (B a' b' - B (U a) (U b)) : ℝ) : ℂ) = (x + y : ℝ) := by
    rw [← hx, ← hy]
    congr 1
    ring
  push_cast at this ⊢
  linear_combination 2 * this

theorem w637096 (h : w950745 Ω j φ) (hσ : ∀ z ∈ M, σ (e z) = e z) (k : w682678 j φ B σ)
    (k' : w682678 j φ B' σ) : B = B' := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  refine w937746 m0 fun i i' => ?_
  have h1 := hm _ (w757262 i)
  have h2 := hm _ (w757262 i')
  generalize m • v381367 g i = x at h1
  generalize m • v381367 g i' = y at h2
  obtain ⟨n, hn⟩ := exists_nat_gt |B x y - B' x y|
  have n1 : (0 : ℝ) < n := (abs_nonneg _).trans_lt hn
  have n0 : n ≠ 0 := by exact_mod_cast n1.ne'
  have c : ∀ x : V (Fin g), n • (n : ℝ)⁻¹ • x = x := fun x => by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ n1.ne']
  obtain ⟨a, ha⟩ := (w666731 h hσ ((n : ℝ)⁻¹ • x)).2
  obtain ⟨b, hb⟩ := (w666731 h hσ ((n : ℝ)⁻¹ • y)).2
  have a1 := (w738016 hσ ha n).2 (by rwa [c])
  have w747348 := (w738016 hσ hb n).2 (by rwa [c])
  have q := (k n a b _ _ n0 a1 w747348 ha hb).symm.trans (k' n a b _ _ n0 a1 w747348 ha hb)
  rw [← w381542, ← w381542] at q
  obtain ⟨z, hz⟩ := w431108 (r := (B x y - B' x y) / n) (mul_right_cancel₀
    (w384488 ((2 * n : ℕ) * (B' ((n : ℝ)⁻¹ • x) ((n : ℝ)⁻¹ • y) : ℝ))) (by
      have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n0
      rw [← w340837, one_mul, ← q]
      congr 1
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      push_cast
      field_simp
      ring))
  have : |(z : ℝ)| < 1 := by rwa [← hz, abs_div, abs_of_pos n1, div_lt_one n1]
  rw [Int.abs_lt_one_iff.1 (show |z| < 1 by exact_mod_cast this), Int.cast_zero,
    div_eq_zero_iff] at hz
  exact sub_eq_zero.1 (hz.resolve_right n1.ne')

theorem v485831 (h : w950745 Ω j φ) (n0 : n ≠ 0) (ha : j (n • a) = 0) (hb : j (n • b) = 0) :
    ∃ z, e z = ex (16 * sym a b) ^ (2 * n) := by
  obtain ⟨l, hl⟩ := w803498.1 (h.ker.1 ha)
  obtain ⟨l', hl'⟩ := w803498.1 (h.ker.1 hb)
  have := w319795 l l'
  rw [hl, hl', ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, w370283,
    w542873] at this
  refine w730007 e (@IsAlgebraic.of_pow _ _ _ _ e.toAlgebra _ n (Nat.pos_of_ne_zero n0) ?_)
  rw [← pow_mul, ← w381542, w001669 (t := 0) (16 * (l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1)) (by
    have := congrArg ((↑) : ℝ → ℂ) this
    push_cast at this ⊢
    linear_combination 32 * this), w287139]
  exact @isAlgebraic_one _ _ _ _ e.toAlgebra _

theorem w361913 (h : w950745 Ω j φ) : {B | Int j B}.Countable := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  refine Set.Countable.mono (fun B k => ?_) (Set.Countable.preimage
    (f := fun (B : LinearMap.BilinForm ℝ (V (Fin g))) (i : (Fin g ⊕ Fin g) × (Fin g ⊕ Fin g)) =>
      B (m • v381367 g i.1) (m • v381367 g i.2)) (Set.countable_univ_pi fun _ =>
      Set.countable_range ((↑) : ℤ → ℝ)) fun B B' k => w937746 m0 fun i i' => congrFun k (i, i'))
  intro i _
  obtain ⟨z, hz⟩ := k _ (hm _ (w757262 i.1)) _ (hm _ (w757262 i.2))
  exact ⟨z, hz.symm⟩

theorem w680729 (h : w950745 Ω j φ) : ∃ S : Finset w340002, ∀ γ : v419327 M, (∀ z ∈ S, γ.1 z = z) →
    ∀ σ : RingAut ℂ, (∀ z, σ (e z) = e (γ.1 z)) → w682678 j φ (w582664 g) σ := by
  have w357546 : ∀ {γ : v419327 M} {σ : RingAut ℂ}, (∀ z, σ (e z) = e (γ.1 z)) → ∀ z ∈ M, σ (e z) = e z :=
    fun {γ σ} h z hz => by rw [h, γ.2 z hz]
  have := (w361913 h).to_subtype
  have fin : ∀ (n : ℕ) a b, n ≠ 0 → j (n • a) = 0 → j (n • b) = 0 → ∃ S : Finset w340002,
      ∀ (γ γ' : v419327 M) (σ σ' : RingAut ℂ), (∀ z, σ (e z) = e (γ.1 z)) →
      (∀ z, σ' (e z) = e (γ'.1 z)) → (∀ z ∈ S, γ'.1 z = γ.1 z) →
      (∀ a', w988684 j φ σ a a' → w988684 j φ σ' a a') ∧ (∀ b', w988684 j φ σ b b' → w988684 j φ σ' b b') ∧
        σ (ex (16 * sym a b) ^ (2 * n)) = σ' (ex (16 * sym a b) ^ (2 * n)) := fun n a b n0 ha hb => by
    classical
    obtain ⟨S, hS⟩ := w306542 h n0 ha
    obtain ⟨S', hS'⟩ := w306542 h n0 hb
    obtain ⟨z, hz⟩ := v485831 h n0 ha hb
    exact ⟨insert z (S ∪ S'), fun γ γ' σ σ' h₃ h₄ h₅ => ⟨hS σ σ' (w357546 h₃) (w357546 h₄) fun z hz => by
      rw [h₃, h₄, h₅ z (by simp [hz])], hS' σ σ' (w357546 h₃) (w357546 h₄) fun z hz => by
      rw [h₃, h₄, h₅ z (by simp [hz])], by rw [← hz, h₃, h₄, h₅ z (by simp)]⟩⟩
  obtain ⟨B, γ₀, S, -, k⟩ := w973555 (M := M) (ι := {B | Int j B}) ∅
    (fun B => {γ | ∀ σ : RingAut ℂ, (∀ z, σ (e z) = e (γ.1 z)) → w682678 j φ B.1 σ})
    (fun γ _ => by
      obtain ⟨σ₀, h₀⟩ := w141057 e γ.1
      obtain ⟨B, F, a1, -, a2⟩ := conj h (w357546 h₀)
      refine ⟨⟨B, a1⟩, fun σ hσ n a b a' b' n0 ha hb m m' => ?_⟩
      obtain ⟨S, hS⟩ := fin n a b n0 ha hb
      obtain ⟨u₁, w188269, u₃⟩ := hS γ γ σ σ₀ hσ h₀ fun _ _ => rfl
      exact u₃.trans (w017650 (w357546 h₀) a1 (fun n n0 => let ⟨U, _, k⟩ := a2 n n0
        ⟨U, fun a ha => ⟨(k a ha).1, (k a ha).2.2⟩⟩) n a b a' b' n0 ha hb (u₁ _ m) (w188269 _ m')))
    fun B γ _ q => by
      simp only [Set.mem_ofPred_eq, w682678, not_forall] at q
      obtain ⟨σ, hσ, n, a, b, a', b', n0, ha, hb, m, m', q⟩ := q
      obtain ⟨S, hS⟩ := fin n a b n0 ha hb
      refine ⟨S, fun γ' _ h₂ h₃ => ?_⟩
      obtain ⟨σ', h'⟩ := w141057 e γ'.1
      obtain ⟨u₁, w188269, u₃⟩ := hS γ γ' σ σ' hσ h' h₂
      exact q (u₃.trans (h₃ σ' h' n a b a' b' n0 ha hb (u₁ _ m) (w188269 _ m')))
  refine ⟨S, fun γ hγ σ hσ n a b a' b' n0 ha hb m m' => ?_⟩
  obtain ⟨σ₀, h₀⟩ := w141057 e γ₀.1
  obtain ⟨a'', q⟩ := (w666731 h (w357546 h₀) a').1
  obtain ⟨b'', q'⟩ := (w666731 h (w357546 h₀) b').1
  have e1 := k γ₀ (by simp) (fun _ _ => rfl) σ₀ h₀ n a' b' a'' b'' n0 ((w738016 (w357546 hσ) m n).1 ha)
    ((w738016 (w357546 hσ) m' n).1 hb) q q'
  have e2 := k (γ₀ * γ) (by simp) (fun z hz => congrArg γ₀.1 (hγ z hz)) (σ₀ * σ)
    (fun z => (congrArg σ₀ (hσ z)).trans (h₀ _)) n a b a'' b'' n0 ha hb (w674439 m q) (w674439 m' q')
  refine (σ₀.injective (e2.trans e1.symm)).trans ?_
  simp [w582664]

end w672824

open w672824 w242173.K.w561525 in
open w521204 (w803498 v381367 w757262 w151758 w582664 w937746) in
theorem w950745.v008408 [NumberField M] {j : V (Fin g) →+ A} {φ : w217432.v050344 (e '' M) →* Module.End ℤ A}
    (h : w950745 Ω j φ) :
    ∃ S : Finset w340002, ∀ σ : w217432.v050344 (e '' M), (∀ z ∈ S, σ.1 (e z) = e z) → ∀ n : ℕ, n ≠ 0 →
      ∃ (U : V (Fin g) →ₗ[ℝ] V (Fin g)) (d : ℂ), (∀ l ∈ w433119 g, U l ∈ w433119 g) ∧ ∀ a, n • a ∈ w433119 g →
        φ σ (j a) = j (U a) ∧ σ.1 (w385834 Ω a) = d * w385834 Ω (U a) ∧
          ∀ b, n • b ∈ w433119 g → σ.1 (ex (sym a b)) = ex (sym (U a) (U b)) := by
  classical
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨S₀, h₀⟩ := w680729 h
  obtain ⟨c, hc⟩ : ∃ c, c = 16 * m := ⟨_, rfl⟩
  have c0 : c ≠ 0 := by omega
  have c1 : ((2 * c : ℕ) : ℝ) ≠ 0 := by positivity
  have inv : ∀ {k : ℕ} (x : V (Fin g)), (k : ℝ) ≠ 0 → k • (k : ℝ)⁻¹ • x = x := fun x hk => by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ hk]
  choose S hS using fun i => w306542 h (n := m * (2 * c))
    (a := ((2 * c : ℕ) : ℝ)⁻¹ • v381367 g i) (by positivity) (by
      rw [mul_smul, inv _ c1]
      exact hm _ (w757262 i))
  refine ⟨S₀ ∪ Finset.univ.biUnion S, fun ⟨σ, h₁⟩ h₂ n n0 => ?_⟩
  obtain ⟨γ, hσ⟩ := w488465 e (K := M) fun z hz => h₁ _ ⟨z, hz, rfl⟩
  have hγ (z) (hz : z ∈ S₀ ∪ Finset.univ.biUnion S) : γ.1 z = z :=
    e.injective ((hσ z).symm.trans (h₂ z hz))
  have w357546 : ∀ z ∈ M, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  obtain ⟨B, F, a1, a2, a3⟩ := conj h w357546
  obtain rfl := w637096 h w357546 (w017650 w357546 a1 fun n n0 => let ⟨U, _, k⟩ := a3 n n0
    ⟨U, fun a ha => ⟨(k a ha).1, (k a ha).2.2⟩⟩)
    (h₀ γ (fun z hz => hγ z (Finset.mem_union_left _ hz)) σ hσ)
  obtain ⟨f1, f2⟩ := a2 fun _ _ => rfl
  obtain ⟨U, d, hU⟩ := a3 (m * (n * (2 * c)) * 4) (by positivity)
  let Λ : AddSubgroup (V (Fin g)) := (w433119 g).comap (nsmulAddMonoidHom (n * (2 * c)))
  have four : ∀ x : V (Fin g), 4 • (4 : ℝ)⁻¹ • x = x := fun x => by
    simpa only [Nat.cast_ofNat] using inv (k := 4) x (by norm_num)
  have l1 : ∀ a ∈ Λ, j ((m * (n * (2 * c)) * 4) • (4 : ℝ)⁻¹ • a) = 0 := fun a ha => by
    rw [mul_smul, four, mul_smul]
    exact hm _ ha
  have w079641 : ∀ a ∈ Λ, w988684 j φ σ a (U a) := fun a ha => (hU a (by
    rw [mul_smul, smul_comm, map_nsmul, mul_smul, hm ((n * (2 * c)) • a) ha, smul_zero])).1
  have w166225 : ∀ {k : ℕ} a, k ∣ n * (2 * c) → k • a ∈ w433119 g → a ∈ Λ := fun a ⟨r, hr⟩ ha => by
    change (n * (2 * c)) • a ∈ w433119 g
    rw [hr, mul_comm, mul_smul]
    exact nsmul_mem ha r
  have u0 : ∀ i, ((2 * c : ℕ) : ℝ)⁻¹ • (U (v381367 g i) - v381367 g i) ∈ w433119 g := fun i => by
    have := h.ker.1 (w197710 (w079641 _ (w166225 _ (dvd_mul_left _ _) ((inv _ c1).symm ▸ w757262 i)))
      (hS i 1 σ (fun _ _ => rfl) w357546 (fun z hz => ((hσ z).trans (congrArg e (hγ z
        (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hz⟩))))).symm) _
        (w952067 _)))
    rwa [map_smul, ← smul_sub] at this
  have u1 : ∀ l, ∃ l', U (w502884 l) = w502884 l + ((2 * c : ℕ) : ℝ) • w502884 l' := fun l => by
    obtain ⟨l', e⟩ := w803498.1 (w151758 (G := (w433119 g).comap
      (((2 * c : ℕ) : ℝ)⁻¹ • (U - LinearMap.id)).toAddMonoidHom) u0 (w803498.2 ⟨l, rfl⟩))
    exact ⟨l', by
      rw [e]
      exact eq_add_of_sub_eq' (smul_inv_smul₀ c1 _).symm⟩
  have w850106 : ∀ a ∈ Λ, ∀ b ∈ Λ, σ (ex (sym a b)) = ex (sym (U a) (U b)) := fun a ha b hb => by
    have := (hU _ (l1 a ha)).2.2 _ (l1 b hb)
    simp only [w582664, LinearMap.mk₂_apply] at this
    simp only [map_smul, w370283, w542873] at this
    convert this using 3 <;> push_cast <;> ring
  have : NeZero c := ⟨c0⟩
  obtain ⟨d', hd⟩ := w878712.v537254 (σ := σ) (m := c) h.sg h.sg (hc ▸ ⟨8 * m, by ring⟩) h.sg.w499379 f1
    h.sg.w202960 (fun l => by
      rw [← Int.cast_natCast, ← w586524, h.sg.w518426, Even.neg_one_zpow ⟨8 * m * c * (l.1 ⬝ᵥ l.2), by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul, hc]
        push_cast
        ring⟩, one_smul])
    (fun l => by
      rw [Nat.cast_smul_eq_nsmul, hc, mul_smul]
      exact f2 _ (hm _ (w803498.2 ⟨l, rfl⟩))) U Λ (c := d)
    (fun l => (u1 l).elim fun l' e => ⟨(c : ℤ) • l', by
      rw [e, w240570, w586524, w586524, smul_smul]
      push_cast
      rfl⟩)
    (fun l l' e => (u1 l).elim fun l'' e' => ⟨l' + (-2 : ℤ) • l'', by
      rw [w240570, w586524, smul_add, ← e, e']
      push_cast
      module⟩)
    (fun a ha => by
      have := (hU _ (l1 a ha)).2.1
      rwa [← map_nsmul, four] at this) w850106
    (fun l => w166225 _ (one_dvd _) (by simpa using w803498.2 ⟨l, rfl⟩))
    fun b => w166225 (k := c) _ ⟨n * 2, by ring⟩ ((w827110 b).elim fun l e =>
      w803498.2 ⟨l, by rw [← e, Nat.cast_smul_eq_nsmul]⟩)
  have w285968 : ∀ a, n • a ∈ w433119 g → a ∈ Λ := fun a => w166225 a (dvd_mul_right _ _)
  refine ⟨U, d', fun l hl => ?_, fun a ha => ⟨(w079641 a (w285968 a ha)).2, hd a (w285968 a ha),
    fun b hb => w850106 a (w285968 a ha) b (w285968 b hb)⟩⟩
  obtain ⟨l, rfl⟩ := w803498.1 hl
  obtain ⟨l', e⟩ := u1 l
  rw [e, Nat.cast_smul_eq_nsmul]
  exact add_mem hl (nsmul_mem (w803498.2 ⟨l', rfl⟩) _)

end w892023.J
