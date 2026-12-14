import P.M19671
set_option autoImplicit false

noncomputable section
namespace w258468.w008528.w682678
open MvPolynomial
open Fintype (card)
open scoped Polynomial
variable {k σ τ ι ν R S : Type} [Field k] [CommRing R] [CommRing S]

variable (k) in
structure w560912 [Algebra k R] (B : ℕ → R → Prop) : Prop where
  mono : ∀ {a b x}, a ≤ b → B a x → B b x
  add : ∀ {a x y}, B a x → B a y → B a (x + y)
  mul : ∀ {a b x y}, B a x → B b y → B (a + b) (x * y)
  w220534 : ∀ c : k, B 0 (algebraMap k R c)

section
variable [Algebra k R] {B : ℕ → R → Prop} (h : w560912 k B) {g : σ → R} (hg : ∀ i, B 1 (g i))
include h hg
theorem w560912.v227210 (e : σ → ℕ) (s : Finset σ) : B (∑ i ∈ s, e i) (∏ i ∈ s, g i ^ e i) := by
  classical
  have o : B 0 1 := map_one (algebraMap k R) ▸ h.w220534 1
  have p : ∀ i n, B n (g i ^ n) := fun i n => by
    induction n with
    | zero => rwa [pow_zero]
    | succ n ih => exact pow_succ (g i) n ▸ h.mul ih (hg i)
  induction s using Finset.induction_on with
  | empty => exact o
  | insert i s n ih =>
    rw [Finset.prod_insert n, Finset.sum_insert n]
    exact h.mul (p i _) ih
theorem w560912.w468006 {N : MvPolynomial σ k} {d : ℕ} (l : N.totalDegree ≤ d) : B d (aeval g N) := by
  rw [aeval_def, eval₂_eq]
  exact Finset.sum_induction _ (B d) (fun _ _ => h.add) (h.mono d.zero_le (map_zero (algebraMap k R) ▸ h.w220534 0)) fun β m =>
    h.mono ((zero_add _).trans_le ((le_totalDegree m).trans l)) (h.mul (h.w220534 _) (h.v227210 hg β β.support))
end

theorem w647677 : w560912 k fun d (A : MvPolynomial σ k) => A.totalDegree ≤ d :=
  ⟨fun a b => b.trans a, fun a b => (totalDegree_add _ _).trans (max_le a b), fun a b => (totalDegree_mul _ _).trans (add_le_add a b),
    fun c => (totalDegree_C c).le⟩

theorem w591178 (c : MvPolynomial ι k) {d : ℕ} (h : c.totalDegree ≤ d) : (C c : MvPolynomial τ _).totalDegree ≤ d ∧
    ∀ α, ((C c : MvPolynomial τ _).coeff α).totalDegree ≤ d := by
  classical
  refine ⟨(totalDegree_C _).trans_le d.zero_le, fun α => ?_⟩
  rw [coeff_C]
  split_ifs
  exacts [h, d.zero_le]

theorem w919220 : w560912 k fun d (Q : MvPolynomial τ (MvPolynomial ι k)) => Q.totalDegree ≤ d ∧ ∀ α, (Q.coeff α).totalDegree ≤ d := by
  classical
  refine ⟨fun a b => ⟨b.1.trans a, fun α => (b.2 α).trans a⟩, fun a b => ⟨(totalDegree_add _ _).trans (max_le a.1 b.1), fun α => ?_⟩,
    fun a b => ⟨(totalDegree_mul _ _).trans (add_le_add a.1 b.1), fun α => ?_⟩, fun c => w591178 _ (totalDegree_C c).le⟩
  · simpa using w647677.add (a.2 α) (b.2 α)
  · rw [coeff_mul]
    exact totalDegree_finsetSum_le fun x _ => w647677.mul (a.2 _) (b.2 _)

theorem w766565 (i : τ) : (X i : MvPolynomial τ (MvPolynomial ι k)).totalDegree ≤ 1 ∧
    ∀ α, ((X i : MvPolynomial τ (MvPolynomial ι k)).coeff α).totalDegree ≤ 1 := by
  classical
  refine ⟨(totalDegree_X i).le, fun α => ?_⟩
  rw [X, coeff_monomial]
  split_ifs <;> simp

theorem box (σ : Type) [Fintype σ] (d : ℕ) : ∃ F : Finset (σ →₀ ℕ), F.card ≤ (d + 1) ^ card σ ∧ ∀ β, β ∈ F ↔ ∑ i ∈ β.support, β i ≤ d := by
  classical
  refine ⟨((Fintype.piFinset fun _ => Finset.range (d + 1)).image Finsupp.equivFunOnFinite.symm).filter fun β => ∑ i ∈ β.support, β i ≤ d,
    (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp)), fun β => Finset.mem_filter.trans (and_iff_right_of_imp fun h =>
      Finset.mem_image.2 ⟨β, Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le ((Finsupp.le_degree i β).trans h)), by simp⟩)⟩

def v424036 (F : Finset (σ →₀ ℕ)) (g : F → R) : MvPolynomial σ R := ∑ β, monomial β.1 (g β)
def v494659 (F : Finset (σ →₀ ℕ)) (g : F → R) (z : σ → R) : R := ∑ β, g β * ∏ i ∈ β.1.support, z i ^ β.1 i

variable {F : Finset (σ →₀ ℕ)}
theorem w635550 (f : R →+* S) (g : F → R) (z : σ → S) : eval₂ f z (v424036 F g) = v494659 F (fun β => f (g β)) z := by
  simp only [v424036, v494659, eval₂_sum, eval₂_monomial, Finsupp.prod]
theorem w074144 (f : R →+* S) (g : F → R) (z : σ → R) : f (v494659 F g z) = v494659 F (fun β => f (g β)) fun i => f (z i) := by
  simp only [v494659, map_sum, map_mul, map_prod, map_pow]
theorem w629876 (g : F → R) (β : F) : (v424036 F g).coeff β = g β := by
  classical
  simp [v424036, coeff_monomial]
theorem w598952 (g : F → R) {β : σ →₀ ℕ} (h : β ∉ F) : (v424036 F g).coeff β = 0 := by
  classical
  rw [v424036, coeff_sum]
  exact Finset.sum_eq_zero fun γ _ => by rw [coeff_monomial, if_neg fun e : γ.1 = β => h (e ▸ γ.2)]
theorem w382350 {P : MvPolynomial σ R} (h : P.support ⊆ F) : (v424036 F fun β => P.coeff β) = P := MvPolynomial.ext _ _ fun β => by
  by_cases m : β ∈ F
  · exact w629876 _ ⟨β, m⟩
  · rw [w598952 _ m, notMem_support_iff.1 fun u => m (h u)]
theorem w991574 (g : F → R) {d : ℕ} (h : ∀ β ∈ F, ∑ i ∈ β.support, β i ≤ d) : (v424036 F g).totalDegree ≤ d :=
  totalDegree_finsetSum_le fun β _ => (totalDegree_monomial_le _ _).trans (h _ β.2)
theorem w838843 {g : F → MvPolynomial ν k} {z : σ → MvPolynomial ν k} {a d : ℕ} (hg : ∀ β, (g β).totalDegree ≤ a) (hz : ∀ i, (z i).totalDegree ≤ 1)
    (h : ∀ β ∈ F, ∑ i ∈ β.support, β i ≤ d) : (v494659 F g z).totalDegree ≤ a + d :=
  totalDegree_finsetSum_le fun β _ => w647677.mul (hg β) ((w647677.v227210 hz _ _).trans (h _ β.2))

theorem w307637 [Infinite k] {P Q : MvPolynomial τ (MvPolynomial ι k)} (h : ∀ a z, eval₂ (eval z) a P = eval₂ (eval z) a Q) : P = Q :=
  MvPolynomial.ext _ _ fun α => MvPolynomial.funext fun z => by
    rw [← coeff_map, ← coeff_map, MvPolynomial.funext (p := map (eval z) P) (q := map (eval z) Q) fun a => by rw [eval_map, eval_map, h]]

theorem w206100 (a : τ → k) (z : ι → k) (g : σ → MvPolynomial τ (MvPolynomial ι k)) (N : MvPolynomial σ k) :
    eval₂ (eval z) a (aeval g N) = eval (fun i => eval₂ (eval z) a (g i)) N := by
  induction N using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.algebraMap_apply]
  | add p q u v => simp only [map_add, eval₂_add, u, v]
  | mul_X p i u => simp only [map_mul, eval₂_mul, u, aeval_X, eval_X]

theorem w130823 (p q : ι → k) (s : k) (f : MvPolynomial ι k) :
    (aeval (fun i => Polynomial.C (p i) + Polynomial.C (q i) * Polynomial.X) f).eval s = eval₂ (RingHom.id k) (fun i => p i + q i * s) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q u v => simp only [map_add, Polynomial.eval_add, eval₂_add, u, v]
  | mul_X p i u => simp [u]

theorem v036057 {V I : Type} [Fintype ν] [Fintype V] {B : ℕ} (hB : card (ν ⊕ V) ≤ B) (E : I → MvPolynomial (ν ⊕ V) k) (hE : ∀ i, (E i).totalDegree ≤ B) :
    ∃ M ≤ B, ∃ (T : Set (MvPolynomial (Fin M) k)) (e : ν ↪ Fin M), (∀ A ∈ T, A.totalDegree ≤ B) ∧
      (· ∘ e) '' {x | ∀ A ∈ T, eval x A = 0} = {t | ∃ w : V → k, ∀ i, eval (Sum.elim t w) (E i) = 0} := by
  have ε := Fintype.equivFin (ν ⊕ V)
  refine ⟨_, hB, Set.range fun i => rename ε (E i), Function.Embedding.inl.trans ε.toEmbedding,
    Set.forall_mem_range.2 fun i => (totalDegree_rename_le _ _).trans (hE i), Set.ext fun t => ⟨?_, ?_⟩⟩
  · rintro ⟨x, h, rfl⟩
    refine ⟨x ∘ ε ∘ Sum.inr, fun i => ?_⟩
    have := h _ ⟨i, rfl⟩
    rw [eval_rename, ← Sum.elim_comp_inl_inr (x ∘ ε)] at this
    exact this
  · rintro ⟨w, h⟩
    refine ⟨Sum.elim t w ∘ ε.symm, Set.forall_mem_range.2 fun i => ?_, funext fun i => by simp⟩
    rw [eval_rename, Function.comp_assoc, ε.symm_comp_self]
    exact h i

theorem w644784 [Infinite k] {A : Type} {s G : Finset A} (sub : s ⊆ G) {r : A → k[X]} (off : ∀ α, α ∉ s → r α = 0) {δ : ℕ} (hr : ∀ α, (r α).natDegree ≤ δ) :
    (∃ B : A → k[X], (∃ α, (r α).coeff δ ≠ 0) ∧ (∀ α, (B α).natDegree ≤ δ) ∧ ∑ α ∈ s, B α * r α = 1) ↔
      ∃ (B : G → Fin (δ + 1) → k) (w : G → k) (ρ : Fin δ → k), (∀ x, ∑ α, w α * (r α).eval x = x ^ δ + ∑ j, ρ j * x ^ j.1) ∧
        ∀ x, ∑ α, (∑ j, B α j * x ^ j.1) * (r α).eval x = 1 := by
  classical
  have e : ∀ B : A → k[X], ∑ α ∈ s, B α * r α = ∑ α : G, B α * r α := fun B =>
    (Finset.sum_subset sub fun α _ n => by rw [off α n, mul_zero]).trans (Finset.sum_coe_sort G fun α => B α * r α).symm
  constructor
  · rintro ⟨B, ⟨α, n⟩, b, o⟩
    have m : α ∈ G := sub (by_contra fun u => n (by simp [off α u]))
    refine ⟨fun α j => (B α).coeff j, Pi.single ⟨α, m⟩ ((r α).coeff δ)⁻¹, fun j => ((r α).coeff δ)⁻¹ * (r α).coeff j, fun x => ?_, fun x => ?_⟩
    · simp only [Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hr α)), Finset.sum_range_succ, mul_add, inv_mul_cancel_left₀ n, add_comm,
        Finset.sum_range, Finset.mul_sum]
      simp only [mul_assoc]
    · have := congrArg (Polynomial.eval x) ((e B).symm.trans o)
      rw [Polynomial.eval_finset_sum, Polynomial.eval_one] at this
      refine Eq.trans (Finset.sum_congr rfl fun β _ => ?_) this
      rw [Polynomial.eval_mul, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (b β)), Finset.sum_range]
  · rintro ⟨B, w, ρ, a, b⟩
    refine ⟨fun α => if h : α ∈ G then ∑ j, Polynomial.C (B ⟨α, h⟩ j) * Polynomial.X ^ j.1 else 0, not_forall.1 fun z => ?_, fun α => ?_,
      (e _).trans (Polynomial.funext fun x => ?_)⟩
    · have u : ∑ α : G, Polynomial.C (w α) * r α = Polynomial.X ^ δ + ∑ j, Polynomial.C (ρ j) * Polynomial.X ^ j.1 :=
        Polynomial.funext fun x => by simpa [Polynomial.eval_finset_sum] using a x
      have v := congrArg (Polynomial.coeff · δ) u
      simp only [Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_degree_lt (Polynomial.degree_sum_fin_lt ρ)] at v
      simp [z] at v
    · dsimp only
      split_ifs
      · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ j.2)
      · simp
    · simpa [Polynomial.eval_finset_sum] using b x

theorem v088713 [Fintype ν] [Fintype ι] (N : MvPolynomial (τ ⊕ ι ⊕ ν) k) (F F' : Finset (ι →₀ ℕ)) (G : Finset (τ →₀ ℕ)) {n δ B : ℕ} (hN : N.totalDegree ≤ n)
    (hF : ∀ β ∈ F, ∑ i ∈ β.support, β i ≤ n) (hF' : ∀ β ∈ F', ∑ i ∈ β.support, β i ≤ n) (hG : ∀ β ∈ G, ∑ i ∈ β.support, β i ≤ n) (w747348 : 3 * n + 2 ≤ B)
    (w583709 : card ν + (F.card + F.card + (card ι + card ι + (G.card * F'.card + G.card * (δ + 1) + (G.card + δ)))) ≤ B) :
    ∃ M ≤ B, ∃ (T : Set (MvPolynomial (Fin M) k)) (e : ν ↪ Fin M), (∀ A ∈ T, A.totalDegree ≤ B) ∧
      (· ∘ e) '' {x | ∀ A ∈ T, eval x A = 0} = {t | ∃ (c u : F → k) (P : G → F' → k) (p q : ι → k) (A : G → Fin (δ + 1) → k) (w : G → k) (ρ : Fin δ → k),
        (∀ a z, eval (Sum.elim a (Sum.elim z t)) N = v494659 F c z * v494659 G (fun α => v494659 F' (P α) z) a) ∧ ∑ β, u β * c β = 1 ∧
        (∀ s, ∑ α, w α * v494659 F' (P α) (fun i => p i + q i * s) = s ^ δ + ∑ j, ρ j * s ^ j.1) ∧
          ∀ s, ∑ α, (∑ j, A α j * s ^ j.1) * v494659 F' (P α) (fun i => p i + q i * s) = 1} := by
  let V := (F ⊕ F) ⊕ (ι ⊕ ι) ⊕ (G × F' ⊕ G × Fin (δ + 1)) ⊕ G ⊕ Fin δ
  let y : V → MvPolynomial (ν ⊕ V) k := fun v => X (.inr v)
  let r : k → G → MvPolynomial (ν ⊕ V) k := fun s α => v494659 F' (fun β => y (.inr (.inr (.inl (.inl (α, β))))))
    fun i => y (.inr (.inl (.inl i))) + y (.inr (.inl (.inr i))) * C s
  have w223984 : ∀ v, (y v).totalDegree ≤ 1 := fun v => (totalDegree_X _).le
  have c0 : ∀ (c : k) d, (C c : MvPolynomial (ν ⊕ V) k).totalDegree ≤ d := fun c d => (totalDegree_C c).trans_le d.zero_le
  have r1 : ∀ s α, (r s α).totalDegree ≤ 1 + n := fun s α => w838843 (fun _ => w223984 _) (fun i => w647677.add (w223984 _) (w647677.mul (w223984 _) (c0 s 0))) hF'
  have w582664 : ∀ {x z : MvPolynomial (ν ⊕ V) k}, x.totalDegree ≤ B → z.totalDegree ≤ B → (x - z).totalDegree ≤ B := fun a b =>
    (totalDegree_sub _ _).trans (max_le a b)
  obtain ⟨M, l, T, e, h1, h2⟩ := v036057 (k := k) (V := V) (B := B) (by simpa [V] using w583709) (Sum.elim
    (fun x : (τ → k) × (ι → k) => aeval (Sum.elim (fun i => C (x.1 i)) (Sum.elim (fun i => C (x.2 i)) fun i => X (.inl i))) N -
      v494659 F (fun β => y (.inl (.inl β))) (fun i => C (x.2 i)) *
        v494659 G (fun α => v494659 F' (fun β => y (.inr (.inr (.inl (.inl (α, β)))))) fun i => C (x.2 i)) fun i => C (x.1 i))
    (Sum.elim (fun _ : Unit => ∑ β, y (.inl (.inr β)) * y (.inl (.inl β)) - C 1) (Sum.elim
      (fun s : k => ∑ α, y (.inr (.inr (.inr (.inl α)))) * r s α - (C (s ^ δ) + ∑ j, y (.inr (.inr (.inr (.inr j)))) * C (s ^ j.1)))
      fun s : k => ∑ α, (∑ j, y (.inr (.inr (.inl (.inr (α, j))))) * C (s ^ j.1)) * r s α - C 1))) (by
    rintro (x | _ | s | s)
    · exact w582664 (w647677.w468006 (by rintro (i | i | i); exacts [c0 _ 1, c0 _ 1, (totalDegree_X _).le]) (by omega))
        ((w647677.mul (w838843 (fun _ => w223984 _) (fun _ => c0 _ 1) hF) (w838843 (fun _ => w838843 (fun _ => w223984 _) (fun _ => c0 _ 1) hF') (fun _ => c0 _ 1) hG)).trans
          (by omega))
    · exact w582664 (totalDegree_finsetSum_le fun _ _ => (w647677.mul (w223984 _) (w223984 _)).trans (by omega)) (c0 _ _)
    · exact w582664 (totalDegree_finsetSum_le fun _ _ => (w647677.mul (w223984 _) (r1 _ _)).trans (by omega))
        (w647677.add (c0 _ _) (totalDegree_finsetSum_le fun _ _ => (w647677.mul (w223984 _) (c0 _ 0)).trans (by omega)))
    · exact w582664 (totalDegree_finsetSum_le fun _ _ => (w647677.mul (totalDegree_finsetSum_le fun _ _ => w647677.mul (w223984 _) (c0 _ 0)) (r1 _ _)).trans (by omega))
        (c0 _ _))
  refine ⟨M, l, T, e, h1, h2.trans (Set.ext fun t => ?_)⟩
  have u : ∀ (w : V → k) (a : τ → k) (z : ι → k), eval (Sum.elim t w) (aeval (Sum.elim (fun i => C (a i)) (Sum.elim (fun i => C (z i)) fun i => X (.inl i))) N) =
      eval (Sum.elim a (Sum.elim z t)) N := fun w a z => (comp_aeval_apply _ (aeval (Sum.elim t w)) N).trans
    (congrArg (aeval · N) (funext (by rintro (i | i | i) <;> simp)))
  simp only [Set.mem_setOf_eq, Sum.forall, Prod.forall, Sum.elim_inl, Sum.elim_inr, map_sub, map_mul, map_add, map_sum, w074144, u, r, y, eval_X, eval_C,
    sub_eq_zero, forall_const]
  exact ⟨fun ⟨w, h⟩ => ⟨_, _, _, _, _, _, _, _, h⟩, fun ⟨c, u, P, p, q, A, w, ρ, h⟩ => ⟨Sum.elim (Sum.elim c u) (Sum.elim (Sum.elim p q)
    (Sum.elim (Sum.elim (Function.uncurry P) (Function.uncurry A)) (Sum.elim w ρ))), h⟩⟩

theorem v952775 {n a b f f' g δ Y : ℕ} (h : n + 1 ≤ Y) (ha : a ≤ n) (hb : b ≤ n) (hf : f ≤ Y) (hf' : f' ≤ Y) (hg : g ≤ Y) (hδ : δ ≤ n) :
    3 * n + 2 ≤ 9 * (Y * Y) ∧ a + (f + f + (b + b + (g * f' + g * (δ + 1) + (g + δ)))) ≤ 9 * (Y * Y) := by
  have := Nat.le_mul_self Y
  have := Nat.mul_le_mul hg hf'
  have := Nat.mul_le_mul hg (show δ + 1 ≤ Y by omega)
  omega

end w258468.w008528.w682678

namespace w258468.w008528
open MvPolynomial w682678
open Fintype (card)

theorem w844389 (lin : w258468.w013658) (w292559 : w341306.w618655.w087046) : w258468.w687109 := by
  have c1 : Computable fun n : ℕ => (n + 1) ^ (n + 1) := ((w292559 (· + 1) (· + 1)).2 Computable.succ Computable.succ).2.2.1
  refine ⟨fun n => 9 * ((n + 1) ^ (n + 1) * (n + 1) ^ (n + 1)), ((w292559 (fun _ => 9) _).2 (Computable.const 9) ((w292559 _ _).2 c1 c1).2.1).2.1,
    fun n k _ _ _ τ ι ν _ _ _ N hc hN δ => ?_⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (n + 1) ^ (n + 1) := ⟨_, rfl⟩
  simp only [← hY]
  have w253539 : n + 1 ≤ Y := hY ▸ Nat.le_self_pow n.succ_ne_zero _
  have w223984 : ∀ d e, d ≤ n → e ≤ n → (d + 1) ^ e ≤ Y := fun d e a b =>
    hY ▸ (Nat.pow_le_pow_left (Nat.succ_le_succ a) e).trans (Nat.pow_le_pow_right n.succ_pos (b.trans n.le_succ))
  have w236842 : ∀ t, (w582664 t N).totalDegree ≤ n ∧ ∀ α, ((w582664 t N).coeff α).totalDegree ≤ n := fun t => w919220.w468006 (by
    rintro (i | i | i)
    exacts [w766565 i, w591178 _ (totalDegree_X i).le, w591178 _ ((totalDegree_C _).trans_le zero_le_one)]) hN
  have ev : ∀ t a z, eval₂ (eval z) a (w582664 t N) = eval (Sum.elim a (Sum.elim z t)) N := fun t a z => (w206100 a z _ N).trans
    (congrArg (eval · N) (funext (by rintro (i | i | i) <;> simp)))
  have dg : ∀ t (c : MvPolynomial ι k) P, c ≠ 0 → w582664 t N = C c * P → ∀ α ∈ P.support,
      ∑ i ∈ α.support, α i ≤ n ∧ c.totalDegree + (P.coeff α).totalDegree ≤ n := fun t c P c0 e α m => by
    have u : (w582664 t N).coeff α = c * P.coeff α := by rw [e, coeff_C_mul]
    refine ⟨(le_totalDegree (mem_support_iff.2 (u.trans_ne (mul_ne_zero c0 (mem_support_iff.1 m))))).trans (w236842 t).1, ?_⟩
    rw [← totalDegree_mul_of_isDomain c0 (mem_support_iff.1 m), ← u]
    exact (w236842 t).2 α
  by_cases hδ : δ ≤ n
  swap
  · obtain ⟨M, l, T, e, h1, h2⟩ := v036057 (k := k) (ν := ν) (V := Empty) (B := 9 * (Y * Y)) (by
      have := Nat.le_mul_self Y
      simp only [Fintype.card_sum, Fintype.card_eq_zero]
      omega) (fun _ : Unit => 1) fun _ => by simp
    refine ⟨M, l, _, e, ⟨T, h1, rfl⟩, h2.trans (Set.ext fun t => ⟨fun ⟨w, h⟩ => absurd (h ()) (by simp), fun ⟨c, c0, P, p, u⟩ => absurd ?_ hδ⟩)⟩
    exact p.2 ▸ Finset.sup_le fun α m => (Nat.le_add_left _ _).trans (dg t c P c0 u α m).2
  obtain ⟨F, f1, f2⟩ := box ι n
  obtain ⟨F', w611070, w189500⟩ := box ι δ
  obtain ⟨G, g1, g2⟩ := box τ n
  obtain ⟨w747348, w583709⟩ := v952775 w253539 (a := card ν) (b := card ι) (by omega) (by omega) (f1.trans (w223984 _ _ le_rfl (by omega)))
    (w611070.trans (w223984 _ _ hδ (by omega))) (g1.trans (w223984 _ _ le_rfl (by omega))) hδ
  obtain ⟨M, l, T, e, h1, h2⟩ := v088713 N F F' G hN (fun β => (f2 β).1) (fun β m => ((w189500 β).1 m).trans hδ) (fun β => (g2 β).1) w747348 w583709
  refine ⟨M, l, _, e, ⟨T, h1, rfl⟩, h2.trans (Set.ext fun t => ?_)⟩
  have e1 : ∀ (c : F → k) (P : G → F' → k), w582664 t N = C (v424036 F c) * v424036 G (fun α => v424036 F' (P α)) ↔
      ∀ a z, eval (Sum.elim a (Sum.elim z t)) N = v494659 F c z * v494659 G (fun α => v494659 F' (P α) z) a := fun c P => by
    have u : ∀ a z, eval₂ (eval z) a (C (v424036 F c) * v424036 G fun α => v424036 F' (P α)) = v494659 F c z * v494659 G (fun α => v494659 F' (P α) z) a := fun a z => by
      rw [eval₂_mul, eval₂_C, w635550]
      exact congrArg₂ (· * v494659 G · a) (w635550 (RingHom.id k) c z) (funext fun α => w635550 (RingHom.id k) (P α) z)
    exact ⟨fun h a z => by rw [← ev, h, u], fun h => w307637 fun a z => by rw [ev, h, u]⟩
  have e2 : ∀ P : G → F' → k, w841992 δ (v424036 G fun α => v424036 F' (P α)) ↔ ∃ (p q : ι → k) (A : G → Fin (δ + 1) → k) (w : G → k) (ρ : Fin δ → k),
      (∀ s, ∑ α, w α * v494659 F' (P α) (fun i => p i + q i * s) = s ^ δ + ∑ j, ρ j * s ^ j.1) ∧
        ∀ s, ∑ α, (∑ j, A α j * s ^ j.1) * v494659 F' (P α) (fun i => p i + q i * s) = 1 := fun P => by
    have d : ∀ α, ((v424036 G fun α => v424036 F' (P α)).coeff α).totalDegree ≤ δ := fun α => by
      by_cases m : α ∈ G
      · exact (congrArg totalDegree (w629876 _ ⟨α, m⟩)).trans_le (w991574 _ fun β => (w189500 β).1)
      · simp [w598952 _ m]
    refine (lin k ι τ δ _).trans ((and_iff_right d).trans (exists₂_congr fun p q => (w644784 (G := G)
      (fun α m => by_contra fun u => mem_support_iff.1 m (w598952 _ u)) (fun α m => by rw [notMem_support_iff.1 m, map_zero]) fun α =>
        (aeval_natDegree_le _ (d α) _ (n := 1) fun i => by
          rw [add_comm]
          exact Polynomial.natDegree_linear_le).trans_eq (mul_one δ)).trans ?_))
    simp only [w130823, w629876, w635550, RingHom.id_apply]
  constructor
  · rintro ⟨c, u, P, p, q, A, w, ρ, a, b, h⟩
    refine ⟨v424036 F c, fun z => one_ne_zero (b.symm.trans (Finset.sum_eq_zero fun β _ => ?_)), _, (e2 P).2 ⟨p, q, A, w, ρ, h⟩, (e1 c P).2 a⟩
    rw [← w629876 c β, z]
    simp
  · rintro ⟨c, c0, P, pr, u⟩
    have P0 : P ≠ 0 := fun z => not_isUnit_zero (pr.1 0 fun α => by simp [z])
    obtain ⟨α, m⟩ := support_nonempty.2 P0
    have s1 : c.support ⊆ F := fun β b => (f2 β).2 ((le_totalDegree b).trans ((Nat.le_add_right _ _).trans (dg t c P c0 u α m).2))
    have s2 : (v424036 G fun α => v424036 F' fun β => (P.coeff α).coeff β) = P :=
      (congrArg (v424036 G) (funext fun α => w382350 fun β b => (w189500 β).2 ((le_totalDegree b).trans (((lin k ι τ δ P).1 pr).1 α)))).trans
        (w382350 fun α m => (g2 α).2 (dg t c P c0 u α m).1)
    obtain ⟨β, b⟩ := support_nonempty.2 c0
    obtain ⟨p, q, A, w, ρ, h⟩ := (e2 fun α β => (P.coeff α).coeff β).1 (s2.symm ▸ pr)
    classical
    refine ⟨fun β => c.coeff β, Pi.single ⟨β, s1 b⟩ (c.coeff β)⁻¹, _, p, q, A, w, ρ, (e1 _ _).1 (by rw [s2, w382350 s1, u]), ?_, h⟩
    simp only [Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact inv_mul_cancel₀ (mem_support_iff.1 b)

end w258468.w008528
