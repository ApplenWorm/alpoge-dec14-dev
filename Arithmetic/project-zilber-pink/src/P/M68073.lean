import P.M41910

set_option autoImplicit false
noncomputable section
namespace w175273.N
open Matrix Complex Filter Topology w581521 w581521.N w581521.N.w019269 MvPolynomial
open w810138 (w300491 w478944)
open w810138.v028199 (w745872 v957874 Germ w239087)
open w581521.N.w082629 (w657071 v749107)
open w581521.N.w593959 (v674267)

section
variable {A W Φ : Type} (ε : ℝ) (H : Φ → ℝ → A → W → Prop) (Res : Φ → A → W → Prop)
def w830823 (𝔊 : Set (A × W)) : Prop := ∃ C : ℝ, ∀ (f : Φ) (T : ℝ) (S : Finset A) (v : A → W), 1 ≤ T →
  (∀ p ∈ S, (p, v p) ∈ 𝔊 ∧ H f T p (v p)) → C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, Res f p (v p')
variable {ε H Res}
theorem w830823.v738330 {n : Type} [Fintype n] {𝔊 : n → Set (A × W)} (h : ∀ i, w830823 ε H Res (𝔊 i)) {w903369 : Set (A × W)}
    (hc : ∀ p ∈ w903369, ∃ i, p ∈ 𝔊 i) : w830823 ε H Res w903369 := by
  classical
  choose C hC using h
  refine ⟨∑ i, C i, fun f X S v hX hS hcard => ?_⟩
  have a1 : S.card ≤ ∑ i, (S.filter fun p => (p, v p) ∈ 𝔊 i).card := by
    refine le_trans (Finset.card_le_card fun p hp => ?_) Finset.card_biUnion_le
    obtain ⟨i, hi⟩ := hc _ (hS p hp).1
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_filter.2 ⟨hp, hi⟩⟩
  have a2 : ∑ i, C i * X ^ ε < ∑ i, ((S.filter fun p => (p, v p) ∈ 𝔊 i).card : ℝ) := by
    rw [← Finset.sum_mul]
    exact hcard.trans_le (by exact_mod_cast a1)
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt a2
  obtain ⟨p, hp, p', hp', hD⟩ := hC i f X _ v hX (fun p hp =>
    ⟨(Finset.mem_filter.1 hp).2, (hS p (Finset.mem_filter.1 hp).1).2⟩) hi
  exact ⟨p, (Finset.mem_filter.1 hp).1, p', (Finset.mem_filter.1 hp').1, hD⟩
end

section
variable {X σ κ : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {φ : X → σ → ℂ}
theorem w601988 (h : w863079 𝓡 φ) (P : MvPolynomial σ ℂ) : (fun x => eval (φ x) P) ∈ 𝓡 := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact 𝓡.algebraMap_mem c
  | add p q hp hq => simp only [map_add]; exact add_mem hp hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact mul_mem hp (h i)
theorem w059053 [Fintype σ] (h : w863079 𝓡 φ) (A : (σ → ℂ) →ₗ[ℂ] κ → ℂ) : w863079 𝓡 fun x => A (φ x) := by
  classical
  simpa only [← A.pi_apply_eq_sum_univ] using h.v714144 fun i => A fun j => if i = j then 1 else 0
theorem w710725 (i : σ) : (fun x => x i) ∈ w657071 σ := ⟨MvPolynomial.X i, fun _ => eval_X _⟩
variable (𝓡) in
def v499387 (Q : X → Prop) : Prop := ∃ (L : Type) (_ : Fintype L) (f : X → L → ℂ), w863079 𝓡 f ∧ ∀ x, Q x ↔ ∀ l, f x l = 0
theorem v499387.v873474 {Q Q' : X → Prop} (h : v499387 𝓡 Q) (h' : v499387 𝓡 Q') : v499387 𝓡 fun x => Q x ∧ Q' x :=
  let ⟨_, _, f, a, b⟩ := h
  let ⟨_, _, f', a', b'⟩ := h'
  ⟨_, inferInstance, fun x => Sum.elim (f x) (f' x), Sum.rec a a', fun x => (and_congr (b x) (b' x)).trans
    (Sum.forall (p := fun l => Sum.elim (f x) (f' x) l = 0)).symm⟩
theorem w798690 [Fintype κ] {A : X → Matrix κ κ ℂ} (h : w508730 𝓡 A) : v499387 𝓡 fun x => A x = 0 :=
  ⟨κ × κ, inferInstance, fun x e => A x e.1 e.2, fun e => h e.1 e.2, fun x => Matrix.ext_iff.symm.trans
    (Prod.forall (p := fun e => A x e.1 e.2 = 0)).symm⟩
theorem w716311 {D : w063846} {v : X → w427199 D.n ℂ} (h : w508730 𝓡 v) (x₀ : w295602 D.n ℝ) : v499387 𝓡 fun x => D.w746031 (v x) x₀ :=
  (w798690 (((w508730.const _).mul h).mul (w508730.const _))).v873474 (w798690 (((w508730.const _).mul h).mul (w508730.const _)))
theorem w032408 {D : w063846} {v : X → w427199 D.n ℂ} (h : w508730 𝓡 v) : w508730 𝓡 fun x => v674267 (v x) := ((w508730.const _).mul h.v159054).mul (w508730.const _)
end

variable {K : ℕ} {κ : Type}
def w098575 (x : κ → ℂ) : Prop := ∀ k, x k ∈ (⊥ : Subring ℂ)
def w422311 (A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ) : Prop := ∀ ζ, w098575 ζ → w098575 (A ζ)
def w467797 (A : κ → Fin K → ℤ) : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ := (Matrix.of fun k j => (A k j : ℂ)).mulVecLin
theorem w626103 (A : κ → Fin K → ℤ) (s : Fin K → ℂ) : w467797 A s = v957874 A s := rfl
theorem w970781 (A : κ → Fin K → ℤ) : w422311 (w467797 A) := fun ζ h k =>
  show ∑ j, (A k j : ℂ) * ζ j ∈ _ from sum_mem fun j _ => mul_mem (intCast_mem _ _) (h j)
theorem w780635 (j : Fin K) : w098575 (Pi.single j 1) := fun i => by
  rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
def Box (c : ℝ) (ζ : Fin K → ℂ) : Prop := ∀ j, 0 ≤ (ζ j).im ∧ |(ζ j).re| ≤ c

theorem w295311 (h0 : w239087) (δ : ℕ) {ι α : Type} (κ β : Type) [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
    {F : (Fin K → ℂ) → α → ℂ} {𝔉 : Set (Fin K → ℂ)} {c : ℝ} (box : ∀ ζ ∈ 𝔉, Box c ζ)
    (w464246 : ∀ q ∈ closure (w745872 '' 𝔉), w863079 (w356276 q) F) {w287700 : (ι → ℂ) → (Fin K → ℂ) → Prop}
    (hR : v499387 (w657071 (ι ⊕ Fin K)) fun x => w287700 (fun e => x (.inl e)) fun j => x (.inr j)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (T : ℝ) (S : Finset (Fin K → ℂ)) (v : (Fin K → ℂ) → ι → ℤ) (f : β → MvPolynomial α ℂ), 1 ≤ T →
      (∀ k, (f k).totalDegree ≤ δ) →
      (∀ p ∈ S, p ∈ 𝔉 ∧ (∀ k, eval (F (w745872 p)) (f k) = 0) ∧ w287700 (fun e => v p e) p ∧ ∀ e, |(v p e : ℝ)| ≤ T) →
      (∀ p' ∈ S, ∃ A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ, w422311 A ∧ (∀ j k, ‖A (Pi.single j 1) k‖ ≤ T) ∧
        (∀ s ζ, A s = 0 → w287700 (fun e => v p' e) ζ → w287700 (fun e => v p' e) (ζ + s)) ∧
        ∀ p ∈ S, w287700 (fun e => v p' e) p → ∀ k, ‖A p k‖ ≤ T) →
      C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, Germ (fun d ζ => (∀ k, eval (F (w745872 ζ)) (f k) = 0) ∧ w287700 d ζ) (v p') p := by
  classical
  obtain ⟨L, _, r, r1, r2⟩ := hR
  choose R hR using r1
  obtain rfl : w287700 = w810138.v028199.v667774 R := funext fun d => funext fun ζ => propext ((r2 (Sum.elim d ζ)).trans
    (forall_congr' fun l => Eq.congr_left (hR l _).symm))
  let J : Finset (α →₀ ℕ) := Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => δ)
  obtain ⟨C, hC⟩ := h0 K (Finset.univ.sup fun l => (R l).totalDegree) ι L κ J β (fun b x => ∏ k, F x k ^ b.1 k) 𝔉 c box
    (fun q hq b => Finset.analyticAt_fun_prod _ fun k _ => AnalyticAt.fun_pow (w464246 q hq k) _) ε hε
  refine ⟨C, fun T S v f hT hf hS hA hc => ?_⟩
  have hE : ∀ ζ, (∀ k, eval (F (w745872 ζ)) (f k) = 0) ↔ w810138.v028199.w273579 (fun (b : J) x => ∏ k, F x k ^ b.1 k)
      (fun k b => (f k).coeff b.1) ζ := fun ζ => forall_congr' fun k => by
    rw [eval_eq', Finset.sum_subset (s₂ := J) (fun b hb => Finset.mem_Iic.2 fun i =>
      ((monomial_le_degreeOf i hb).trans (degreeOf_le_totalDegree _ i)).trans (hf k))
      (fun b _ hb => by rw [notMem_support_iff.1 hb, zero_mul]), ← Finset.sum_coe_sort J]
  simp only [hE] at hS ⊢
  refine hC T S v _ R hT (fun l => Finset.le_sup (f := fun l => (R l).totalDegree) (Finset.mem_univ l)) hS
    (fun p' hp' => ?_) hc
  obtain ⟨A, a1, a2, a3, w560602⟩ := hA p' hp'
  choose B hB using fun k j => Subring.mem_bot.1 (a1 _ (w780635 j) k)
  obtain rfl : A = w467797 B := LinearMap.pi_ext' fun j => LinearMap.ext_ring (funext fun k => by simpa [w467797] using (hB k j).symm)
  exact ⟨B, fun k j => by simpa [← hB] using a2 j k, a3, fun p hp h =>
    (pi_norm_le_iff_of_nonneg (by linarith)).2 (w560602 p hp h)⟩

structure w713444 {G : ℕ} {α : Type} (θ : w300491 G → α → ℂ) (Λ : (Fin K → ℂ) →ₗ[ℂ] w300491 G) (A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ) (c₀ : κ → ℂ)
    (𝔉 : Set (Fin K → ℂ)) (c : ℝ) (F : (Fin K → ℂ) → α → ℂ) : Prop where
  int : (∀ ζ, w098575 ζ → ∀ a b, Λ ζ a b ∈ (⊥ : Subring ℂ)) ∧ w422311 A
  w419095 : ∀ ζ, (Λ ζ).IsSymm
  inj : Set.InjOn Λ {ζ | A ζ = c₀}
  box : ∀ ζ ∈ 𝔉, A ζ = c₀ ∧ Box c ζ
  par : ∀ ζ, w478944 (F (w745872 ζ)) (θ (Λ ζ))
  w464246 : ∀ q ∈ closure (w745872 '' 𝔉), w863079 (w356276 q) F
def w229605 {G : ℕ} {α : Type} (θ : w300491 G → α → ℂ) (𝔊 : Set (w300491 G)) : Prop := ∃ (K : ℕ) (κ : Type) (_ : Fintype κ), ∃ Λ A c₀ 𝔉 c F,
  w713444 (K := K) (κ := κ) θ Λ A c₀ 𝔉 c F ∧ 𝔊 ⊆ Λ '' 𝔉
structure w304216 {D : w063846} {α : Type} (θ : w295602 D.n ℝ → α → ℂ) (x₀ : w295602 D.n ℝ) (G : (Fin K → ℂ) → w427199 D.n ℂ)
    (Z : (Fin K → ℂ) →ₗ[ℂ] w295602 D.n ℂ) (A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ) (𝔉 : Set (Fin K → ℂ)) (c : ℝ)
    (F : (Fin K → ℂ) → α → ℂ) : Prop where
  mem : x₀ ∈ D.X
  int : w422311 Z ∧ w422311 A
  pm : ∀ (X : Type) (𝓡 : Subalgebra ℂ (X → ℂ)) ζ, w863079 𝓡 ζ → w508730 𝓡 fun x => G (ζ x)
  aut : ∀ ζ, v298013 D (G ζ)
  add : ∀ ζ s, A s = 0 → G (ζ + s) = D.e2 (Z s) * G ζ
  box : ∀ ζ ∈ 𝔉, Box c ζ ∧ (∀ k, ‖A ζ k‖ ≤ c) ∧ ‖Z ζ + (2 * I) • v337716 (v749107 (G ζ) x₀)‖ ≤ c ∧ w165337 D (G ζ) x₀ (v749107 (G ζ) x₀)
  loc : ∀ p ∈ 𝔉, ∀ᶠ ζ in 𝓝 p, (w165337 D (G ζ) x₀ (v749107 (G p) x₀) → ζ = p) ∧ ∀ y, w165337 D (G ζ) x₀ y → w478944 (F (w745872 ζ)) (θ y)
  w464246 : ∀ q ∈ closure (w745872 '' 𝔉), w863079 (w356276 q) F
def v821721 {D : w063846} {α : Type} (θ : w295602 D.n ℝ → α → ℂ) (𝔊 : Set (w295602 D.n ℝ)) : Prop := ∃ (K : ℕ) (κ : Type) (_ : Fintype κ),
  ∃ x₀ G Z A 𝔉 c F, w304216 (K := K) (κ := κ) θ x₀ G Z A 𝔉 c F ∧ 𝔊 ⊆ (fun ζ => v749107 (G ζ) x₀) '' 𝔉
end w175273.N
