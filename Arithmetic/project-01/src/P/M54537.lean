import P.M22286
import P.M48643
import P.M42217
import P.M63649
import P.M83603
import P.M59915
import P.M53693
set_option autoImplicit false
noncomputable section
namespace w249175.P.w538980
open Matrix w123946 w242173.K w892023 w872523.P.w515290
open w872523 (v930430 w099627 w170420)
open w810138 (w613553 w499241 w805591 w814766)
open w217432 (w340002)
variable {h : ℕ} {W : w810138.w300491 h}

theorem w296646 {e : w340002 →+* ℂ} {ε θ c} (w457948 : w558391 e W c ε θ) {a b : w811617 (Fin h)} (q : w972854 4 ε θ a = w972854 4 ε θ b) :
    a - b ∈ w829584 (Fin h) := by
  have v : ∀ a, w242173.K.v821038 4 W (v382633 a) = c • (e ∘ w972854 4 ε θ a) := fun a => by
    rw [← w239205.T.w407663.w689758]
    funext i
    simp only [w972854, w457948.w456816, ← w457948.ex, map_mul, Pi.smul_apply, Function.comp, smul_eq_mul]
    ring
  obtain ⟨l, hl⟩ := w239205.T.w407663.inj w457948.sg (a := v382633 a) (a' := v382633 b) (c := 1) (by rw [one_smul, v, v, q])
  refine w663529.w495393.2 ⟨l, ?_⟩
  rw [← add_sub_cancel_left (v382633 b) (w502884 l), ← hl]
  ext <;> simp [v382633]

theorem w703347 {N N' : ℕ} (d : N ∣ N') {a : w811617 (Fin h)} (ha : N • a ∈ w829584 (Fin h)) : N' • a ∈ w829584 (Fin h) := by
  obtain ⟨m, rfl⟩ := d
  rw [mul_comm, mul_smul]
  exact nsmul_mem ha m

theorem w700363 {e : w340002 →+* ℂ} {ε θ c} (w457948 : w558391 e W c ε θ) (k : IntermediateField ℚ w340002)
    (H : ∀ (s : w340002 ≃ₐ[k] w340002) (N : ℕ), N ≠ 0 → ∃ U, w239205.w140551 ε θ s (32 * N) U ∧
      ∀ a, N • a ∈ w829584 (Fin h) → s ∘ w972854 4 ε θ a = w972854 4 ε θ (U a)) : w872523.Over (k.map e.toRatAlgHom) W := by
  refine ⟨w457948.sg, fun σ hσ => ?_⟩
  choose! U hU using H (w872523.P.v949032.g e (k := k.map e.toRatAlgHom) (fun x => ⟨x, x.2, rfl⟩)
    ⟨σ, (mem_fixingSubgroup_iff (RingAut ℂ)).2 hσ⟩)
  have d : ∀ N : ℕ, N ∣ 32 * N := fun N => dvd_mul_left N 32
  obtain ⟨u, mk, -⟩ := w538610 w457948 (σ := σ) (fun x => w872523.P.v949032.w147353 e σ x) U
    (fun N n => ⟨(hU N n).1.1, fun a ha => ⟨((hU N n).1.2 a (w703347 (d N) ha)).1,
      fun b hb => ((hU N n).1.2 a (w703347 (d N) ha)).2 b (w703347 (d N) hb)⟩⟩)
    fun N N' n' w396367 a ha => w296646 w457948 (((hU N (ne_zero_of_dvd_ne_zero n' w396367)).2 a ha).symm.trans ((hU N' n').2 a (w703347 w396367 ha)))
  refine ⟨W, u, 1, mk, ?_⟩
  have o : w810138.v886128 (1 : w810138.w467740 h).1 = 1 := by
    ext i l
    simp [w810138.v886128, one_apply]
  rw [(w810138.w465531 h).1, o]
  exact ((w810138.w465531 h).2.2.1 W).1

def v054026 (y : w613553 h → ℝ) : V (Fin h) := (-(y ∘ .inr), y ∘ .inl)
theorem w713980 (a : V (Fin h)) : ∃ y, v054026 y = a := ⟨Sum.elim a.2 (-a.1), by ext <;> simp [v054026]⟩
theorem w676205 (W : w810138.w300491 h) (y : w613553 h → ℝ) : w443008 W (v054026 y) = w805591 W *ᵥ fun i => (y i : ℂ) := by
  ext i
  simp [w443008, v054026, w805591, w242173.K.w040329, mulVec, dotProduct, one_apply, add_comm]
theorem w211417 (x y : w613553 h → ℝ) : sym (v054026 x) (v054026 y) = x ⬝ᵥ v930430 ℝ (-J (Fin h) ℤ) *ᵥ y := by
  simp [sym, v054026, J, dotProduct, mulVec, one_apply, add_comm]
theorem w066893 (s : W ∈ w499241 h) : Function.Injective fun x : w613553 h → ℝ => w805591 W *ᵥ fun i => (x i : ℂ) := fun x y e => by
  have := w239205.T.w218122 s ((w676205 W x).trans (e.trans (w676205 W y).symm))
  ext (i | i)
  exacts [congrFun (congrArg Prod.snd this) i, neg_injective (congrFun (congrArg Prod.fst this) i)]
theorem w301611 : w805591 W * (fromRows 1 0 : Matrix (w613553 h) (Fin h) ℝ).map Complex.ofReal = 1 := by
  ext i l
  simp [w805591, mul_apply, one_apply, apply_ite Complex.ofReal]

def v858588 (b : w810138.v460876 h ℤ) : w811617 (Fin h) →ₗ[ℚ] w811617 (Fin h) := co.toLinearMap ∘ₗ (v930430 ℚ b).mulVecLin ∘ₗ co.symm.toLinearMap
theorem w865496 (b : w810138.v460876 h ℤ) (y : w613553 h → ℚ) : v858588 b (co y) = co (v930430 ℚ b *ᵥ y) := by simp [v858588]
def w396549 : w810138.v460876 h ℤ →+ (w811617 (Fin h) →ₗ[ℚ] w811617 (Fin h)) := .mk' v858588 fun a b => LinearMap.ext fun v => by
  obtain ⟨y, rfl⟩ := co.surjective v
  rw [LinearMap.add_apply, w865496, w865496, w865496, w170420, add_mulVec, map_add]
theorem w978296 (b : w810138.v460876 h ℤ) : ∀ l ∈ w829584 (Fin h), v858588 b l ∈ w829584 (Fin h) := fun l m => by
  obtain ⟨y, rfl⟩ := co.surjective l
  obtain ⟨z, rfl⟩ := w648181.1 m
  rw [w865496]
  exact w648181.2 ⟨b *ᵥ z, by ext i; simp [mulVec, dotProduct]⟩
theorem w708886 (y : w811617 (Fin h) →ₗ[ℚ] w811617 (Fin h)) (hy : ∀ l ∈ w829584 (Fin h), y l ∈ w829584 (Fin h)) : ∃ a, v858588 a = y := by
  choose m hm using fun k : w613553 h => w648181.1 (show co (co.symm (y (co (Pi.single k 1)))) ∈ _ by
    rw [co.apply_symm_apply]
    exact hy _ (w648181.2 ⟨Pi.single k 1, by ext i; simp [Pi.single_apply]⟩))
  refine ⟨(of m)ᵀ, LinearMap.ext fun v => ?_⟩
  obtain ⟨x, rfl⟩ := co.surjective v
  have : v930430 ℚ (of m)ᵀ = LinearMap.toMatrix' (co.symm.toLinearMap ∘ₗ y ∘ₗ co.toLinearMap) := by
    ext i k
    simpa [LinearMap.toMatrix'_apply] using (congrFun (hm k) i).symm
  rw [w865496, this, LinearMap.toMatrix'_mulVec]
  exact co.apply_symm_apply _
theorem v473848 (s : W ∈ w499241 h) {a : w810138.v460876 h ℤ} (l : w270328 W W (v858588 a)) : v930430 ℝ a * -w810138.w040329 W = -w810138.w040329 W * v930430 ℝ a := by
  obtain ⟨N, hN⟩ := l
  exact v957874 s (w881317 s) (w066893 s) (N := N) (D := 1) fun x => by rw [one_smul, ← w105844, ← w105844, ← w865496, hN]

theorem w583767 (s : W ∈ w499241 h) {b : w810138.v460876 h ℤ} (c : v930430 ℝ b * -w810138.w040329 W = -w810138.w040329 W * v930430 ℝ b) :
    (v930430 ℝ b)ᵀ * w814766 W * v930430 ℝ b = w814766 W * v930430 ℝ (J (Fin h) ℤ * (bᵀ * -J (Fin h) ℤ * b)) := by
  have o : -J (Fin h) ℤ * J (Fin h) ℤ = 1 := by rw [Matrix.neg_mul, J_squared, neg_neg]
  rw [← w872523.P.w623878.w267228 s, Matrix.mul_assoc (-w810138.w040329 W)ᵀ, ← w099627, ← Matrix.mul_assoc (-J (Fin h) ℤ), o, Matrix.one_mul,
    w099627, w099627, ← Matrix.mul_assoc (v930430 ℝ b)ᵀ, ← transpose_mul, ← c, transpose_mul]
  simp only [Matrix.mul_assoc]
  rfl

theorem w750059 (s : W ∈ w499241 h) {b : w810138.v460876 h ℤ} {N : w810138.w300491 h} {C : ℝ} (c : v930430 ℝ b * -w810138.w040329 W = -w810138.w040329 W * v930430 ℝ b)
    (hN : ∀ x : w613553 h → ℝ, (w805591 W *ᵥ fun i => ((v930430 ℝ b *ᵥ x) i : ℂ)) = N *ᵥ w805591 W *ᵥ fun i => (x i : ℂ))
    (hq : ∀ x, (v930430 ℝ b *ᵥ x) ⬝ᵥ w814766 W *ᵥ (v930430 ℝ b *ᵥ x) ≤ C * (x ⬝ᵥ w814766 W *ᵥ x)) :
    (∀ a, w443008 W (v382633 (v858588 b a)) = N *ᵥ w443008 W (v382633 a)) ∧ ∀ a a' v v', w443008 W a' = Complex.I • w443008 W a →
      w443008 W v = N *ᵥ w443008 W a → w443008 W v' = N *ᵥ w443008 W a' → sym v' v ≤ C * sym a' a := by
  refine ⟨fun a => ?_, fun a a' v v' e1 e2 w694113 => ?_⟩
  · obtain ⟨y, rfl⟩ := co.surjective a
    rw [w865496, w105844, w105844]
    have := hN fun i => (y i : ℝ)
    simp only [Complex.ofReal_ratCast] at this
    rw [← this]
    congr 1
    ext i
    simp [mulVec, dotProduct]
  obtain ⟨x, rfl⟩ := w713980 a
  obtain ⟨x', rfl⟩ := w713980 a'
  obtain ⟨w, rfl⟩ := w713980 v
  obtain ⟨w', rfl⟩ := w713980 v'
  rw [w676205, w676205] at e1 e2 w694113
  obtain rfl : x' = (-w810138.w040329 W) *ᵥ x := w066893 s (e1.trans (by
    rw [← smul_mulVec, ← w881317 s, ← mulVec_mulVec]
    refine congrArg (w805591 W *ᵥ ·) (funext fun i => ?_)
    generalize -w810138.w040329 W = j
    simp [mulVec, dotProduct]))
  obtain rfl : w = v930430 ℝ b *ᵥ x := w066893 s (e2.trans (hN x).symm)
  obtain rfl : w' = v930430 ℝ b *ᵥ (-w810138.w040329 W) *ᵥ x := w066893 s (w694113.trans (hN _).symm)
  have q : ∀ z, sym (v054026 ((-w810138.w040329 W) *ᵥ z)) (v054026 z) = z ⬝ᵥ w814766 W *ᵥ z := fun z => by
    rw [w211417, ← w872523.P.w623878.w267228 s, ← mulVec_mulVec, dotProduct_mulVec z, vecMul_transpose]
  rw [mulVec_mulVec, c, ← mulVec_mulVec, q, q]
  exact hq x

end w249175.P.w538980
