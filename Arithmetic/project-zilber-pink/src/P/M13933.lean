import P.M35156
import P.M36311
import P.M68073
import P.M21989

set_option autoImplicit false
noncomputable section
namespace w175273.N
open Matrix Complex Filter Topology w581521 w581521.N w581521.N.w019269 w581521.w234091.w544874 w892357
open w810138 (w300491 w478944 w499241)
open w810138.v028199 (w745872)
open w581521.N.w082629 (w657071 v749107)

section
variable {D D' E : w063846} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : w234091.w028215 e) {a : w427199 D.n ℂ} {b : w427199 D'.n ℂ}
theorem w575604 {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {a : X → w427199 D.n ℂ} {b : X → w427199 D'.n ℂ} (u : w508730 𝓡 a) (v : w508730 𝓡 b) :
    w508730 𝓡 fun x => w601501 ℂ e (a x, b x) := fun i j => by
  obtain ⟨i | i, rfl⟩ := e.surjective i <;> obtain ⟨j | j, rfl⟩ := e.surjective j <;> simp only [w970106]
  exacts [u i j, zero_mem _, zero_mem _, v i j]
theorem w527758 {α : Type} {x : w295602 D.n α} {x' : w295602 D'.n α} {P : α → Prop} (u : ∀ i, P (x i)) (v : ∀ i, P (x' i)) (i : Fin E.n) :
    P (w426023 e x x' i) := by
  obtain ⟨i | i, rfl⟩ := e.surjective i <;> rw [w932835]
  exacts [u i, v i]
include h
theorem w911411 (u : v298013 D a) (v : v298013 D' b) : v298013 E (w601501 ℂ e (a, b)) := ⟨by rw [w527365]; exact u.1.mul v.1, fun z => by
  obtain ⟨x, x', rfl⟩ := w133794 e z
  rw [w150287, w091808 h, w091808 h, ← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, u.2, v.2]⟩
theorem w813169 {x y x' y'} (u : w165337 D a x y) (v : w165337 D' b x' y') : w165337 E (w601501 ℂ e (a, b)) (w426023 e x x') (w426023 e y y') :=
  ⟨(w719340 h _ _).2 ⟨u.1, v.1⟩, by rw [w675887 h, w457470, w457470, w150287, w155990, w150287, u.2, v.2]⟩
end

variable {g r K : ℕ} {B : w892357 g} {α α' κ κ' : Type}
def w835565 : w300491 (g + r) →ₗ[ℂ] w300491 g := ⟨⟨w228282.v918804, fun _ _ => rfl⟩, fun _ _ => rfl⟩
def w764599 {G : ℕ} : w300491 G →ₗ[ℂ] w228282.v297605 G → ℂ := ⟨⟨w228282.v676901, fun _ _ => rfl⟩, fun _ _ => rfl⟩
def w184513 {V : Type} [AddCommGroup V] [Module ℂ V] (A : V →ₗ[ℂ] κ → ℂ) (A' : V →ₗ[ℂ] κ' → ℂ) : V →ₗ[ℂ] κ ⊕ κ' → ℂ :=
  ⟨⟨fun x => Sum.elim (A x) (A' x), fun x y => funext (Sum.rec (congrFun (A.map_add x y)) (congrFun (A'.map_add x y)))⟩,
    fun c x => funext (Sum.rec (congrFun (A.map_smul c x)) (congrFun (A'.map_smul c x)))⟩
theorem w105584 {x : B.P r} (h : x ∈ B.X r) : B.v687841 x ∈ B.E.X := (B.w938532.2.1 _ _).2 ⟨B.w979631.2.2.2.2.1.1 h.1.2, h.2⟩

structure w631781 (Θ : B.P r → α → ℂ) (X : (Fin K → ℂ) → B.P r) (Λ : (Fin K → ℂ) →ₗ[ℂ] w300491 (g + r)) (z₀ : w295602 B.E.n ℝ)
    (G : (Fin K → ℂ) → w427199 B.E.n ℂ) (Z : (Fin K → ℂ) →ₗ[ℂ] w295602 B.E.n ℂ) (A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ) (w915899 : (Fin K → ℂ) → Prop)
    (𝔉 : Set (Fin K → ℂ)) (c : ℝ) (F : (Fin K → ℂ) → α → ℂ) : Prop where
  mem : z₀ ∈ B.E.X
  fst : ∀ ζ, (X ζ).1 = Λ ζ
  int : (∀ ζ, w098575 ζ → ∀ a b, Λ ζ a b ∈ (⊥ : Subring ℂ)) ∧ w422311 Z ∧ w422311 A
  pm : ∀ (σ : Type) ζ, w863079 (w657071 σ) ζ → w508730 (w657071 σ) (fun x => G (ζ x)) ∧ v499387 (w657071 σ) fun x => w915899 (ζ x)
  aut : ∀ ζ, v298013 B.E (G ζ)
  add : ∀ ζ s, A s = 0 → G (ζ + s) = B.E.e2 (Z s) * G ζ ∧ (w915899 ζ → w915899 (ζ + s))
  box : ∀ ζ ∈ 𝔉, Box c ζ ∧ (∀ k, ‖A ζ k‖ ≤ c) ∧ ‖Z ζ + (2 * I) • v337716 (B.v687841 (X ζ))‖ ≤ c ∧ w915899 ζ
  w754461 : ∀ ζ : ℂ → Fin K → ℂ, AnalyticAt ℂ ζ 0 → ζ 0 ∈ 𝔉 → AnalyticAt ℂ (fun s => v811181 (X (ζ s))) 0 ∧ ∀ᶠ s in 𝓝 0,
    X (ζ s) ∈ B.X r ∧ w165337 B.E (G (ζ s)) z₀ (B.v687841 (X (ζ s))) ∧ w478944 (F (w745872 (ζ s))) (Θ (X (ζ s))) ∧
      (w915899 (ζ s) → X (ζ s) = X (ζ 0) → ζ s = ζ 0)
  w464246 : ∀ q ∈ closure (w745872 '' 𝔉), w863079 (w356276 q) F
def w121925 (Θ : B.P r → α → ℂ) (𝔊 : Set (B.P r)) : Prop := ∃ (K : ℕ) (κ : Type) (_ : Fintype κ), ∃ X Λ z₀ G Z A w915899 𝔉 c F,
  w631781 (K := K) (κ := κ) Θ X Λ z₀ G Z A w915899 𝔉 c F ∧ 𝔊 ⊆ X '' 𝔉

theorem w423796 {K' : ℕ} (e : Fin K' → Fin K) {𝔉 : Set (Fin K → ℂ)} {w473497 : Set (Fin K' → ℂ)} {F : (Fin K' → ℂ) → α → ℂ}
    (h : ∀ q ∈ closure (w745872 '' w473497), w863079 (w356276 q) F) (s : ∀ ζ ∈ 𝔉, ζ ∘ e ∈ w473497) : ∀ q ∈ closure (w745872 '' 𝔉),
      w863079 (w356276 q) fun q => F (q ∘ e) := fun q hq i => by
  have a : ∀ q, AnalyticAt ℂ (fun q : Fin K → ℂ => q ∘ e) q := fun q => w402188.1 fun j => w402188.2 analyticAt_id (e j)
  exact AnalyticAt.comp (g := fun q => F q i) (h _ (map_mem_closure (continuous_iff_continuousAt.2 fun q => (a q).continuousAt) hq
    (Set.forall_mem_image.2 fun ζ m => ⟨_, s ζ m, rfl⟩)) i) (a q)

theorem v769418 (w109143 : N.w781405) (w059429 : N.w943397) {θ : w300491 (g + r) → α → ℂ} {θ' : w295602 B.D.n ℝ → α' → ℂ} {𝔊 w903369} (h : w229605 θ 𝔊) (h' : v821721 θ' w903369)
    {c₁ : ℝ} (hc : 0 < c₁) : w121925 (w228768 θ θ') {x : B.P r | x.1 ∈ 𝔊 ∧ x.2 ∈ w903369 ∧ w228282.w869835 c₁ x.1} := by
  obtain ⟨K, κ, _, Λ, A, c₀, 𝔉, c, F, h, s⟩ := h
  obtain ⟨K', κ', _, x₀, G, Z, A', w473497, c', F', h', s'⟩ := h'
  obtain ⟨n, ν⟩ := v885041 B.w979631
  obtain ⟨C, hC⟩ := ν.w236842 c₁ hc
  obtain ⟨τ₀, t₀, -⟩ := B.w979631.2.2.2.2.1.2.2 (w082629.w253539 (D := B.w878712))
  obtain ⟨b, w277002, w747348, w583709, w462446, w810668⟩ : ∃ b : ℝ, 0 ≤ b ∧ c ≤ b ∧ c' ≤ b ∧ C ≤ b ∧ ‖c₀‖ ≤ b :=
    ⟨max (max 0 c) (max (max c' C) ‖c₀‖), by simp, by simp, by simp, by simp, by simp⟩
  let f : (Fin (K + K') → ℂ) →ₗ[ℂ] _ := LinearMap.funLeft ℂ ℂ (Fin.castAdd K')
  let f' : (Fin (K + K') → ℂ) →ₗ[ℂ] _ := LinearMap.funLeft ℂ ℂ (Fin.natAdd K)
  refine ⟨K + K', κ ⊕ κ', inferInstance, fun ζ => (Λ (f ζ), v749107 (G (f' ζ)) x₀), Λ ∘ₗ f, w426023 B.e (B.π τ₀) x₀,
    fun ζ => w601501 ℂ B.e (B.w878712.e2 (n (w835565 (Λ (f ζ)) - τ₀)), G (f' ζ)), w900012 ℂ B.e ∘ₗ (n ∘ₗ w835565 ∘ₗ Λ ∘ₗ f).prod (Z ∘ₗ f'),
    w184513 (A ∘ₗ f) (A' ∘ₗ f'), fun ζ => A (f ζ) = c₀, {ζ | f ζ ∈ 𝔉 ∧ f' ζ ∈ w473497 ∧ w228282.w869835 c₁ (Λ (f ζ))}, b,
    fun q i => F (q ∘ Fin.castAdd K') i.1 * F' (q ∘ Fin.natAdd K) i.2, ⟨(w719340 B.w938532 _ _).2 ⟨ν.mem _ t₀, h'.mem⟩, fun _ => rfl,
      ⟨fun ζ z => h.int.1 _ fun _ => z _, fun ζ z => w527758 (P := (· ∈ (⊥ : Subring ℂ))) (ν.int _ ((h.w419095 _).submatrix _)
        fun _ _ => h.int.1 _ (fun _ => z _) _ _) (h'.int.1 _ fun _ => z _), fun ζ z => Sum.rec (h.int.2 _ fun _ => z _)
          (h'.int.2 _ fun _ => z _)⟩, fun σ ζ p => ⟨w575604 (w863079.e2 ?_) (h'.pm _ _ _ fun _ => p _), κ, inferInstance,
      fun x k => A (f (ζ x)) k - c₀ k, fun k => sub_mem (w059053 p (A ∘ₗ f) k) (w863079.const c₀ k), fun x => by
        simp only [sub_eq_zero, funext_iff]⟩, fun ζ => w911411 B.w938532 ((w109143 _).1 _ (ν.nil _)) (h'.aut _), fun ζ t e => ?_,
      fun ζ m => ?_, fun ζ a m => ?_, fun q m i => mul_mem (w423796 _ h.w464246 (fun _ m => m.1) q m i.1)
        (w423796 _ h'.w464246 (fun _ m => m.2.1) q m i.2)⟩, fun x ⟨m, m', m''⟩ => ?_⟩
  · simp only [map_sub]
    exact fun k => sub_mem (w059053 p (n ∘ₗ w835565 ∘ₗ Λ ∘ₗ f) k) (w863079.const (n τ₀) k)
  · have e1 : A (f t) = 0 := funext fun k => congrFun e (.inl k)
    refine ⟨?_, fun u => by simp only [map_add, e1, add_zero]; exact u⟩
    change _ = B.E.e2 (w426023 B.e (n (w835565 (Λ (f t)))) (Z (f' t))) * _
    rw [w205718 B.w938532, ← map_mul, Prod.mk_mul_mk, ← ν.add, ← h'.add _ _ (funext fun k => congrFun e (.inr k)), map_add, map_add,
      map_add, map_add, add_comm (w835565 _), add_sub_assoc]
  · obtain ⟨u1, w780697⟩ := h.box _ m.1
    obtain ⟨v1, v2, v3, -⟩ := h'.box _ m.2.1
    refine ⟨Fin.addCases (fun j => ⟨(w780697 j).1, (w780697 j).2.trans w747348⟩) fun j => ⟨(v1 j).1, (v1 j).2.trans w583709⟩, Sum.rec
      (fun k => ((congrArg norm (congrFun u1 k)).trans_le (norm_le_pi_norm c₀ k)).trans w810668) fun k => (v2 k).trans w583709, ?_, u1⟩
    change ‖w426023 B.e (n (w835565 (Λ (f ζ)))) (Z (f' ζ)) + (2 * I) • v337716 (w426023 B.e _ _)‖ ≤ b
    rw [w457470, w621325, w416178]
    exact (pi_norm_le_iff_of_nonneg w277002).2 (w527758 (P := (‖·‖ ≤ b)) (fun i => (norm_le_pi_norm _ i).trans ((hC _ m.2.2.2.1).trans w462446))
      fun i => (norm_le_pi_norm _ i).trans (v3.trans w583709))
  · have p := w402188.2 a
    have p1 := w059053 p (w764599 ∘ₗ Λ ∘ₗ f)
    obtain ⟨d1, d2⟩ := w082629.w754461 w109143 h'.mem w059429 (h'.pm _ _ _ (w059053 p f')) (fun _ => h'.aut _) (h'.box _ m.2.1).2.2.2
    refine ⟨w402188.1 (Sum.rec p1 (w402188.2 d1)), ?_⟩
    filter_upwards [d2, (w402188.1 (w059053 p f')).continuousAt.eventually (h'.loc _ m.2.1), eventually_all.2 fun i =>
      Metric.tendsto_nhds.1 (AnalyticAt.continuousAt (p1 i)) _ (show 0 < c₁ * c₁ / (g + 1) by positivity)] with t d3 w485701 w531433
    have w644158 : w228282.v918804 (Λ (f (ζ t))) ∈ w499241 g := ⟨(h.w419095 _).submatrix _, w810138.v028199.w327495 (mul_pos hc hc) (w361507 hc m.2.2.2.1)
      ((h.w419095 _).submatrix _) fun i j => (dist_eq_norm _ _).symm.trans_lt (w531433 (_, _))⟩
    obtain ⟨u, u0, u1⟩ := h.par (f (ζ t))
    obtain ⟨v, v0, v1⟩ := w485701.2 _ d3
    refine ⟨⟨⟨h.w419095 _, w644158⟩, d3.1⟩, w813169 B.w938532 (ν.tr _ t₀ _ w644158) d3, ⟨u * v, mul_ne_zero u0 v0, funext fun i => ?_⟩, fun k e =>
      funext (Fin.addCases (congrFun (h.inj k (h.box _ m.1).1 (congrArg Prod.fst e))) (congrFun (w485701.1 ?_)))⟩
    · rw [w228768, u1, v1]
      exact mul_mul_mul_comm _ _ _ _
    · rw [← show v749107 _ _ = v749107 _ _ from congrArg Prod.snd e]
      exact d3
  · obtain ⟨ζ, z, e⟩ := s m
    obtain ⟨ζ', z', e'⟩ := s' m'
    have e1 : f (Fin.addCases ζ ζ') = ζ := funext fun j => by simp [f]
    have e2 : f' (Fin.addCases ζ ζ') = ζ' := funext fun j => by simp [f']
    exact ⟨Fin.addCases ζ ζ', ⟨e1.symm ▸ z, e2.symm ▸ z', by rwa [e1, e]⟩, by simp only [e1, e2]; exact Prod.ext e e'⟩
end w175273.N
