import P.M42851
import P.M91826
import P.M65558
import P.M59743
import P.M15790
set_option autoImplicit false
noncomputable section
namespace w581521.w438664
open Matrix w581521.w380013 w209888.w119390 w795855

theorem w795855.lead : w813283 := fun _ _ _ w042989 z h =>
  ⟨_, Polynomial.leadingCoeff_ne_zero.2 w042989, w482369 w042989 z h _ (.inl rfl), w482369 w042989 z h _ (.inr rfl)⟩

theorem w333840 : w312445 := fun κ κ' _ _ 𝓡 => (w624156 w795855.lead κ κ' 𝓡).elim fun c h => ⟨c + 1, fun x k X fd hX hx s => by
  obtain ⟨z, k', a, b, d, e, f⟩ := h x k X.exp fd (v847862 hX) hx s
  exact ⟨z, k', a, b, d.trans (Nat.mul_le_mul_right _ c.le_succ), fun i => ⟨(e i).1, (e i).2.mono (w569601 hX _ c)⟩, f⟩⟩

namespace w668725
variable {n l c : ℕ} (H : w692049.w555103 n l) (μ : Fin l → ℤ) (w : List (Fin n × Fin c)) (J : Set (Fin n))
def v489123 {A : Type} [CommRing A] (z : Fin c → A) : w427199 n A := (w.map fun p => w476069.x H p.1 (z p.2)).prod
def w287700 : Set (MvPolynomial ((Fin n × Fin n) ⊕ Fin c) ℚ) := {f | ∃ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ ∧ f = v489123 H w (fun r => MvPolynomial.X (.inr r)) i j ∨
  i ∈ J ∧ f = (v489123 H w (fun r => MvPolynomial.X (.inr r)) * of fun i j => MvPolynomial.X (.inl (i, j)) : w427199 n (MvPolynomial _ ℚ)) i j}
theorem w938328 (M : w427199 n ℂ) (z : Fin c → ℂ) : (∀ f ∈ w287700 H μ w J, MvPolynomial.aeval (Sum.elim (fun q : _ × _ => M q.1 q.2) z) f = 0) ↔
    w925180 H μ (v489123 H w z) ∧ ∀ i ∈ J, ∀ j, (v489123 H w z * M) i j = 0 := by
  let φ := (MvPolynomial.aeval (R := ℚ) (Sum.elim (fun q : _ × _ => M q.1 q.2) z)).toRingHom
  have a : φ.mapMatrix (v489123 H w fun r => MvPolynomial.X (.inr r)) = v489123 H w z := by
    rw [v489123, map_list_prod, List.map_map]
    exact congrArg _ (List.map_congr_left fun p _ => (w476069.w124579 φ ((two_ne_zero' ℚ).isUnit.map (algebraMap ℚ _))
      _ _).trans (congrArg _ (MvPolynomial.aeval_X _ _)))
  have b : φ.mapMatrix (v489123 H w (fun r => MvPolynomial.X (.inr r)) * of fun i j => MvPolynomial.X (.inl (i, j))) = v489123 H w z * M := by
    rw [map_mul, a]
    exact congrArg _ (Matrix.ext fun i j => MvPolynomial.aeval_X _ _)
  rw [← b, ← a]
  refine ⟨fun h => ⟨fun i j k => h _ ⟨i, j, .inl ⟨k, rfl⟩⟩, fun i k j => h _ ⟨i, j, .inr ⟨k, rfl⟩⟩⟩, ?_⟩
  rintro ⟨h, h'⟩ _ ⟨i, j, ⟨k, rfl⟩ | ⟨k, rfl⟩⟩
  exacts [h i j k, h' i k j]
theorem w559528 (h : ∀ p ∈ w, H.wt p.1 ≠ 0) (A : Subring ℂ) (z : Fin c → ℂ) (m : ∀ i, z i ∈ A) : v489123 H w z ∈ w476069.G H ⊤ A :=
  Submonoid.mem_sup_right (list_prod_mem fun _ k => by
    obtain ⟨p, k', rfl⟩ := List.mem_map.1 k
    exact Submonoid.subset_closure ⟨p.1, h p k', trivial, _, m _, rfl⟩)

theorem tor (R : ∀ i, H.wt i ≠ 0 → ∀ ν (u : ℂˣ) (a : ℂ), H.w857491 ν u * w476069.x H i a = w476069.x H i ((u ^ (H.wt i ⬝ᵥ ν) : ℂˣ) * a) * H.w857491 ν u)
    {t : w427199 n ℂ} (m : t ∈ w476069.T H ⊤) : (∃ d, (∀ i, d i ≠ 0) ∧ t = diagonal d) ∧ ∀ s : List (Fin n × ℂ), (∀ p ∈ s, H.wt p.1 ≠ 0) →
      ∃ s' : List (Fin n × ℂ), s'.length = s.length ∧ (∀ p ∈ s', H.wt p.1 ≠ 0) ∧
        (s.map fun p => w476069.x H p.1 p.2).prod * t = t * (s'.map fun p => w476069.x H p.1 p.2).prod := by
  have : (∃ d, (∀ i, d i ≠ 0) ∧ t = diagonal d) ∧ ∀ i a, H.wt i ≠ 0 → ∃ a', w476069.x H i a * t = t * w476069.x H i a' := by
    unfold w476069.T at m
    induction m using Submonoid.closure_induction with
    | mem g k =>
      obtain ⟨ν, u, -, -, rfl⟩ := k
      exact ⟨⟨_, fun i => Units.ne_zero _, rfl⟩, fun i a k => ⟨(u ^ (H.wt i ⬝ᵥ ν))⁻¹.1 * a, by rw [R i k, Units.mul_inv_cancel_left]⟩⟩
    | one => exact ⟨⟨1, fun _ => one_ne_zero, rfl⟩, fun i a _ => ⟨a, by rw [mul_one, one_mul]⟩⟩
    | mul g g' _ _ a b =>
      obtain ⟨⟨d, d0, e⟩, a⟩ := a
      obtain ⟨⟨d', w761428, e'⟩, b⟩ := b
      refine ⟨⟨_, fun i => mul_ne_zero (d0 i) (w761428 i), by rw [e, e', diagonal_mul_diagonal]⟩, fun i x k => ?_⟩
      obtain ⟨x, a⟩ := a i x k
      obtain ⟨x, b⟩ := b i x k
      exact ⟨x, by rw [← mul_assoc, a, mul_assoc, b, mul_assoc]⟩
  refine ⟨this.1, fun s h => ?_⟩
  induction s with
  | nil => exact ⟨[], rfl, h, by simp⟩
  | cons p s ih =>
    obtain ⟨s', a, b, e⟩ := ih fun q k => h q (List.mem_cons_of_mem _ k)
    obtain ⟨x, e'⟩ := this.2 p.1 p.2 (h p List.mem_cons_self)
    exact ⟨(p.1, x) :: s', congrArg (· + 1) a, List.forall_mem_cons.2 ⟨h p List.mem_cons_self, b⟩, by
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, mul_assoc, e, ← mul_assoc, e', mul_assoc]⟩
end w668725

open w668725 in
theorem w358394 : w102575 := fun s => by
  classical
  obtain ⟨c₀, -, w507647⟩ := w476069.v011509.w769784 _ _ s.H s.hH.1
  obtain ⟨c₁, -, w072722⟩ := w476069.w175995 _ _ s.H s.hH.1
  have ok : ∀ c, w476069.v364617 c (⊤ : Subring ℂ) := fun c => ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩
  have R := (w072722 ⊤ ℂ ⊤ (ok _)).2
  obtain ⟨c₂, pj⟩ := proj w795855.lead (fun L _ _ => w800825) (Fin 2) (Fin s.s.N)
  choose c hc using fun (w : List (Fin s.s.N × Fin c₀)) J => w624156 w795855.lead _ _ (w287700 s.H s.μ w J)
  refine ⟨(c₂ + 1) * ((List.finite_length_le _ c₀).toFinset ×ˢ Finset.univ).sup c.uncurry + 1, c₀, fun k X L Λ q m fd hX hL g f e => ?_⟩
  obtain ⟨M, m1, w066881, w894543⟩ := pj k _ L fd (v847862 hX) hL g
  obtain ⟨u, u1, w780697, t, w991243, u4⟩ := w507647 ⊤ ℂ ⊤ 1 trivial (ok _) 0 q m (by rwa [w476069.w880083, w476069.w880083, one_mul, mul_one])
  obtain ⟨⟨d, d0, rfl⟩, T⟩ := tor s.H (fun i k => (R.2 i k).2.2.1) w991243
  obtain ⟨u', v1, v2, v3⟩ := T u fun p k => (w780697 p k).1
  obtain ⟨w, z, rfl⟩ := v498322 u' (v1.trans_le u1)
  rw [v3, List.map_map] at u4
  rw [List.length_map] at v1
  have w579066 : ∀ p ∈ w, s.H.wt p.1 ≠ 0 := fun p k => v2 _ (List.mem_map_of_mem k)
  have w733344 : ∀ a, a ∈ w778375 s Λ ↔ a ∈ Submodule.pi {i | s.H.wt i ∉ Λ} fun _ => (⊥ : Submodule ℂ ℂ) := fun a =>
    forall_congr' fun i => not_imp_comm
  obtain ⟨b, k', w456038, w475049, w303567, w824431, w353047⟩ := hc w {i | s.H.wt i ∉ Λ} (fun q => M q.1 q.2) k _ fd
    ((v847862 hX).trans (le_self_pow₀ (by linarith [v847862 hX]) c₂.succ_ne_zero)) (fun q => m1 _ _) ⟨z, (w938328 _ _ _ _ _ _).2
      ⟨fun i j h => (mul_eq_zero.1 ((diagonal_mul d _ i j).symm.trans ((congrFun₂ u4 i j).symm.trans (f i j h)))).resolve_left (d0 i),
        fun i h j => (mul_eq_zero.1 ((diagonal_mul d _ i j).symm.trans (by
          rw [← mul_assoc, show diagonal d * v489123 s.H w z = q from u4.symm]
          exact (w733344 _).1 ((e fun r => M r j).2 fun l => funext fun r => congrFun₂ (w066881 l) r j) i h))).resolve_left (d0 i)⟩⟩
  rw [w938328] at w353047
  have cl := Finset.le_sup (f := c.uncurry) (Finset.mk_mem_product ((List.finite_length_le _ c₀).mem_toFinset.2 (v1.trans_le u1))
    (Finset.mem_univ {i | s.H.wt i ∉ Λ}))
  have w601501 : ∀ v, (∀ l, L l *ᵥ v = 0) → v489123 s.H w b *ᵥ v ∈ w778375 s Λ := fun v h => (w733344 _).2 fun i a => by
    rw [← w894543 v h, mulVec_mulVec]
    exact (Submodule.mem_bot ℂ).2 (Finset.sum_eq_zero (s := .univ) fun j _ => mul_eq_zero_of_left (w353047.2 i a j) (v j))
  refine ⟨k', b, w456038, w475049, w303567.trans (Nat.mul_le_mul_right _ (cl.trans ((Nat.le_mul_of_pos_left _ c₂.succ_pos).trans (Nat.le_succ _)))),
    fun i => ⟨(w824431 i).1, w539048.mono (w539048.up (v847862 hX) (Nat.mul_le_mul_left _ cl) (by rw [pow_mul]; exact (w824431 i).2)) (w569601 hX _ _)⟩,
    _, w559528 _ w w579066 _ b fun i => Subring.subset_closure ⟨i, rfl⟩, w353047.1, fun v => ⟨fun h => (e v).1 ((w733344 _).2 (w661075 (R.1 q m).1.1
      (R.1 _ (w559528 _ w w579066 ⊤ b fun _ => trivial)).1.1 _ (fun v a => (w733344 _).1 (w601501 v ((e v).1 ((w733344 _).2 a)))) v ((w733344 _).1 h))), w601501 v⟩⟩
end w581521.w438664
