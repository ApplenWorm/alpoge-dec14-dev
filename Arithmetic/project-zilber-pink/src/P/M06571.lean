import P.M96196
import P.M49167

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.U
open Matrix w581521.L
open W (w093127 w039537 w921278 w739545 w409063 w056596 w467740 v699051)
open N.A (w553413 w111766 w559729 Dual w103826 w117227 w779923 w448819 w030276 w112414 w973318 w857025)
open N.w931005 (w374330 v401834 w790841 w271337 w128473 w094945)
open scoped N.w931005
open N.A (w656249 w109292 ev w484307 v458626 w279396 w397177 w283858)
open Module (finrank)
variable {n : ℕ} {D : w063846} {x u E w h : w295602 D.n ℝ} {P : w473129 D.n} {T : ℝ} {S : Submodule ℝ (w295602 D.n ℝ)}

theorem w120770 {f : Module.End ℝ (w295602 D.n ℝ)} (k : ∀ v ∈ w061356 D.n, f v ∈ w061356 D.n) : ∃ m : ℤ, LinearMap.trace ℝ _ f = m := by
  choose m hm using fun i => w188514 (P := 1) (k _ (w386199 (P := 1) i)) i
  exact ⟨∑ i, m i, by simp only [LinearMap.trace_eq_matrix_trace ℝ (w007793 1), trace, diag, LinearMap.toMatrix_apply, hm, Int.cast_sum]⟩

theorem w314679 (r : w283858 (N.w931005.w687699 D) S) : ∃ π : Module.End ℝ (w295602 D.n ℝ), (∀ v ∈ w061356 D.n, π v ∈ w061356 D.n) ∧
    ∀ v, π v ∈ S ∧ (v ∈ S → π v = v) := by
  obtain ⟨S', c⟩ := S.exists_isCompl
  obtain ⟨q, hq⟩ : ∃ q : w295602 D.n ℤ →ₗ[ℤ] w295602 D.n ℝ, ∀ a, q a = 0 ↔ w283547 a ∈ S :=
    ⟨((LinearMap.ofIsCompl c 0 S'.subtype).toAddMonoidHom.comp (w059000 _)).toIntLinearMap, fun a => by
      obtain ⟨s, p, t, p', e⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := w283547 a)))
      show LinearMap.ofIsCompl c 0 S'.subtype (w283547 a) = 0 ↔ _
      rw [← e, map_add, LinearMap.ofIsCompl_apply_left c ⟨s, p⟩, LinearMap.ofIsCompl_apply_right c ⟨t, p'⟩, add_mem_cancel_left p,
        LinearMap.zero_apply, zero_add]
      exact ⟨fun z => (show t = 0 from z) ▸ zero_mem _, fun z => Submodule.disjoint_def.1 c.1 t z p'⟩⟩
  obtain ⟨g, hg⟩ := q.rangeRestrict.exists_rightInverse_of_surjective q.range_rangeRestrict
  obtain ⟨A, e⟩ : ∃ A : w427199 D.n ℤ, ∀ a, A *ᵥ a = a - g (q.rangeRestrict a) :=
    ⟨LinearMap.toMatrix' (LinearMap.id - g ∘ₗ q.rangeRestrict), fun a => by rw [← toLin'_apply, toLin'_toMatrix']; rfl⟩
  refine ⟨(A.map (Int.cast : ℤ → ℝ)).mulVecLin, fun _ => w243855 A, fun v => ⟨?_, fun m =>
    (w934931 (W := LinearMap.eqLocus _ LinearMap.id)).2 (fun b p => ?_) ((N.w931005.w058698 r).ge m)⟩⟩
  · rw [← (w007793 1).sum_repr v, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_smul, w011331, mulVecLin_apply, ← w454314, e]
    exact Submodule.smul_mem _ _ ((hq _).1 ((map_sub _ _ _).trans (sub_eq_zero.2
      (congrArg Subtype.val (LinearMap.congr_fun hg (q.rangeRestrict _))).symm)))
  · obtain ⟨B, k⟩ := w459611 (t := of fun i _ => b i) (q := ∏ i, (b i).den) fun i _ =>
      Finset.dvd_prod_of_mem (fun i => (b i).den) (Finset.mem_univ i)
    have w456038 : w283547 B.diag = ((∏ i, (b i).den : ℕ) : ℝ) • w729349 b := funext fun i => (w660928 _ i).trans (congrFun₂ k i i)
    have w475049 := w454314 A B.diag
    rw [e, show q.rangeRestrict B.diag = 0 from Subtype.ext ((hq _).2 (w456038 ▸ S.smul_mem _ p)), map_zero, sub_zero, w456038,
      mulVec_smul] at w475049
    exact (smul_right_injective _ (Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (b i).den_ne_zero)) w475049).symm

variable (D) in
def w413139 (x : w295602 D.n ℝ) (A : ℝ) (S : Submodule ℝ (w295602 D.n ℝ)) : Prop :=
  ∃ s : Set (w295602 D.n ℝ), (∀ v ∈ s, v ∈ w061356 D.n ∧ 𝐐[D, x] v v ≤ A) ∧ S = Submodule.span ℝ s
theorem w413139.mono {A B : ℝ} (g : w413139 D x A S) (l : A ≤ B) : w413139 D x B S :=
  g.imp fun _ a => ⟨fun v m => (a.1 v m).imp_right l.trans', a.2⟩
theorem w413139.map (t : 2 ≤ T) {f : Module.End ℝ (w295602 D.n ℝ)} {i j : ℕ} (g : w413139 D x (T ^ i) S)
    (k : ∀ v ∈ w061356 D.n, f v ∈ w061356 D.n ∧ 𝐐[D, x] (f v) (f v) ≤ T ^ j * 𝐐[D, x] v v) (N : ℕ) :
    w413139 D x (T ^ (i + j * N)) (S.map (f ^ N)) := by
  obtain ⟨s, a, rfl⟩ := g
  refine ⟨_, Set.forall_mem_image.2 fun v m => ?_, Submodule.map_span _ _⟩
  induction N with
  | zero => exact a v m
  | succ N ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact ⟨(k _ ih.1).1, (k _ ih.1).2.trans ((mul_le_mul_of_nonneg_left ih.2 (by positivity)).trans_eq (by ring))⟩

def w694113 (n : ℕ) : ℕ := 1 + (4 * n + 5 + w221971 n + 1 + 1) * n * 4
theorem gen {a : Option (Fin D.n) → ℤ} {ψ : ℤ → ℝ} {γ : ℝ} (Z : w117227 (w374330 D) (v401834 D x) (w007793 P) a ψ h γ) (B : w676976 D x P T) (l : D.n ≤ n)
    (R : w279396 (v401834 D x) x E w) (i : w109292 w) (st : ∀ z ∈ w103826 (w007793 P) a 0, w397177 z (ev w 2)) (w057762 : w283858 (N.w931005.w687699 D) (ev w 2)) (m : ℤ) :
    w413139 D x (T ^ w694113 n) (w656249 w m) := by
  have M := (w530703 D).w646030 x B.1
  have C := Z.C
  have t := B.2.1
  obtain ⟨φ, r⟩ := N.w931005.w022064 (D := D)
  choose π p1 p2 using fun m => w314679 (N.A.w606968 M R i r (fun φ ψ u x z => (v286093.w330584 _ _).trans (by
    rw [w198395, w582984, show w374330 D (w729349 (ψ ∘ u)) x = 0 from z, map_zero, Rat.cast_zero])) w057762 m)
  have w579066 : w103826 (w007793 P) a 0 ≤ w656249 w 0 := fun z k => (N.A.w549006 M R i).2 (st z k)
  obtain ⟨s, hs⟩ : ∃ s : Finset (Fin D.n), ∀ j, j ∈ s ↔ 0 ≤ a (some j) := ⟨Finset.univ.filter fun j => 0 ≤ a (some j), by simp⟩
  obtain ⟨u, hu⟩ : ∃ u, u = ∑ j ∈ s, w374330 D (w007793 P j) w • w833574 P j := ⟨_, rfl⟩
  have u1 : u ∈ w061356 D.n := hu ▸ sum_mem fun j k => w675554 (by
    rw [N.A.w216567 M R i p2 (w579066 (w112414 ((hs j).1 k) (w973318 j)))]
    exact w120770 fun v q => w274503 (w386199 j) (sub_mem (sub_mem (add_mem (add_mem (add_mem (p1 2 v q) (p1 1 v q)) (p1 0 v q))
      (p1 (-1) v q)) q) q)) (w172850 _)
  have w780697 : u - v231836 D • w ∈ w103826 (w007793 P) a 1 := by
    rw [N.A.w475265 C (w442283 (P := P)), ← Finset.sum_add_sum_compl s, hu, sub_add_cancel_left, neg_mem_iff]
    exact sum_mem fun j k => Submodule.smul_mem _ _ (w112414 (by have := mt (hs j).2 (Finset.mem_compl.1 k); omega) (w166004 Z j))
  have w745872 := (R.w745872 M).trans ((w544884 (w915505 B.1)).trans (w548571 l t))
  have w748634 : (-4) ^ 2 ≤ T ^ 4 := by linarith [pow_le_pow_left₀ zero_le_two t 4]
  have w558785 : 𝐐[D, x] w w ≤ T ^ (4 + (n + n)) := by
    rw [R.eq, w857025]
    exact w052607 t w748634 ((C.v840495 _ _).trans (w052607 t w745872 ((C.w226964 _ _).trans_le w745872) (C.w374192 _))) (C.w374192 _)
  have w991243 : 𝐐[D, x] u u ≤ T ^ (4 * n + 5 + w221971 n) := hu ▸ (C.w647654 fun j _ => (w857025 _ _).trans_le (w052607 t ((C.w433707 _ _).trans
    (w052607 t (B.v122109 j) w558785 (C.w374192 _))) ((B.v757872 l).2 j) (C.w374192 _))).trans ((w052607 t (w977868 t (Nat.cast_nonneg _)
      (w548571 ((Finset.card_le_univ s).trans ((Fintype.card_fin _).trans_le l)) t)) le_rfl (by positivity)).trans (w487574 t (by omega)))
  obtain ⟨v1, v2, -⟩ := N.A.w079525 M R i
  have top : w413139 D x (T ^ 1) ⊤ := ⟨_, Set.forall_mem_range.2 fun j => ⟨w386199 j, B.v122109 j⟩, (w007793 P).span_eq.symm⟩
  have step : ∀ k : ℕ, k ≤ 4 → w413139 D x (T ^ (1 + (4 * n + 5 + w221971 n + 1 + 1) * n * k)) (w656249 w (k - 2)) := fun k q => by
    induction k with
    | zero => exact (v2 ((0 : ℕ) - 2) (by norm_num)).symm ▸ top
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : ℤ) - 2 = k - 2 + 1 by omega, (N.A.w990507 M R i).1.w373349 (N.A.w026265 i) w751175 (w579066 (w112414 zero_le_one w780697))
        (Z.F.v509967 fun b v m => w112414 (add_comm b 1).le (Z.F.w059037 _ _ _ w780697 _ m)), add_sub_cancel]
      refine ((ih (by omega)).map t (j := 4 * n + 5 + w221971 n + 1 + 1) (fun v m => ?_) _).mono (w487574 t ?_)
      · rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, LieAlgebra.ad_apply]
        refine ⟨sub_mem (w274503 u1 m) (w675554 ⟨(k - 2) * (w825663 D.L ℤ).det, by rw [Int.cast_mul, v231836]⟩ m), (C.w011492 _ _).trans ?_⟩
        have w824431 : (k : ℝ) ≤ 4 := by exact_mod_cast k.le_succ.trans q
        have d := w533347 t w991243 (((mul_pow ((k - 2 : ℤ) : ℝ) _ 2).trans_le (w052607 t (le_trans (by
          push_cast; nlinarith [k.cast_nonneg (α := ℝ)]) w748634) (B.v757872 l).1 (sq_nonneg _))).trans (w487574 t (by omega)))
        rw [w857025]
        linarith [mul_le_mul_of_nonneg_right (w533347 t d d) (C.w374192 v), C.v840495 u v]
      · rw [Module.finrank_fin_fun, mul_add_one, add_assoc 1]
        gcongr
  rcases (by omega : 3 ≤ m ∨ m ≤ -2 ∨ (m + 2).toNat ≤ 4 ∧ m = (m + 2).toNat - 2) with q | q | ⟨q, e⟩
  · exact ⟨∅, by simp, (v1 m q).trans Submodule.span_empty.symm⟩
  · exact v2 m q ▸ top.mono (w487574 t (Nat.le_add_right _ _))
  · rw [e]
    exact (step _ q).mono (w487574 t (by rw [w694113]; gcongr))

theorem w426365 (m : x ∈ D.X) (l : D.n ≤ n) (t : 2 ≤ T) {e : ℕ} (g : w413139 D x (T ^ e) S) (k : u ∈ S) : ∃ (m : ℕ) (N : Fin m → w295602 D.n ℤ),
    LinearIndependent ℤ N ∧ S = Submodule.span ℝ (Set.range fun j => w283547 (N j)) ∧
      ∀ j, 𝐐[D, x] (w283547 (N j) - u) (w283547 (N j) - u) ≤ T ^ (2 + (n + n + e) + 1 + 1) := by
  obtain ⟨s, a, rfl⟩ := g
  obtain ⟨f, f1, f2, w207706⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ s
  obtain ⟨μ, b⟩ := w079781 m (fun j => (a _ (f1 j)).2) (Submodule.smul_mem _ (2 : ℝ)⁻¹ (f2.ge k))
  choose N hN using fun j => add_mem (w675554 (c := 2) ⟨2, by norm_num⟩ (sum_mem (t := Finset.univ) fun i _ =>
    w675554 ⟨μ i, rfl⟩ (a _ (f1 i)).1)) (a _ (f1 j)).1
  replace hN : ∀ j, w283547 (N j) = _ := hN
  have li : LinearIndependent ℝ fun j => w283547 (N j) := Fintype.linearIndependent_iff.2 fun g z => by
    have w456038 := Fintype.linearIndependent_iff.1 w207706 (fun i => (∑ j, g j) * (2 * μ i) + g i) (by
      simpa only [hN, smul_add, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, ← Finset.sum_smul] using z)
    have w475049 : (∑ j, g j) * ((2 * ∑ i, μ i + 1 : ℤ) : ℝ) = 0 := by
      have := Finset.sum_eq_zero (s := Finset.univ) fun i _ => w456038 i
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at this
      push_cast
      linarith
    simpa only [(mul_eq_zero.1 w475049).resolve_right (Int.cast_ne_zero.2 (by omega)), zero_mul, zero_add] using w456038
  have C := w130284 m
  refine ⟨_, N, .of_comp (w059000 _).toIntLinearMap (li.restrict_scalars' ℤ), (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => ?_)) ((finrank_span_eq_card li).trans (Fintype.card_fin _))).symm, fun j => ?_⟩
  · rw [hN]
    exact add_mem (Submodule.smul_mem _ _ (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (f1 i))))
      (Submodule.subset_span (f1 j))
  · have d := w533347 t (w052607 t (pow_le_pow_left₀ zero_le_two t 2) (b.trans (w052607 t (w977868 t (Nat.cast_nonneg _) (w548571 ((Fintype.card_fin _).trans_le
      ((Submodule.finrank_le _).trans ((Module.finrank_fin_fun ℝ).trans_le l))) t)) le_rfl (by positivity))) (C.w374192 _))
      ((a _ (f1 j)).2.trans (w487574 t (by omega)))
    rw [hN, show (2 : ℝ) • ∑ i, (μ i : ℝ) • f i + f j - u = (2 : ℝ) • (∑ i, (μ i : ℝ) • f i - (2 : ℝ)⁻¹ • u) + f j by module]
    refine (C.w639026 _ _).trans ?_
    rw [w857025]
    linarith [w533347 t d d]

def w013419 {W : ℤ → Submodule ℝ (w295602 D.n ℝ)} (m0 : x ∈ D.X) (R : w279396 (v401834 D x) x E w) (F : w559729 W) (F' : Dual (w374330 D) W)
    (st : ∀ z ∈ W 0, w397177 z (ev w 2)) {m : ℕ} {ν : Fin m → w295602 D.n ℤ} (li : LinearIndependent ℤ ν)
    (hN : ∀ j, w283547 (ν j) ∈ v458626 (w374330 D) (v401834 D x) x w 0) : D.w498032 :=
  ⟨m, ν, ∅, ⟨isCompact_empty, Set.empty_subset _⟩, li, N.w931005.w067924 (w530703 D) m0 R hN,
    ((w530703 D).v392561 m0 R F F' st).elim fun _ w113447 => N.w931005.v585129 (w530703 D) m0 R hN w113447 N.w303720.w638194, 0, fun _ _ _ h => h.elim⟩

theorem w357938 : w767859 := fun n => by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 2 + (n + n + w694113 n) + 1 + 1 := ⟨_, rfl⟩
  refine ⟨2 * δ + 3 * n + 14, by omega, fun D l T C y x h s τ κ C0 g w357546 => ?_⟩
  obtain ⟨P, a, ψ, Z, B, rfl⟩ := w659545 g
  have M := (w530703 D).w646030 x B.1
  have C := Z.C
  have t := B.2.1
  have w586492 := mul_pos (Nat.cast_pos.2 C0) (Real.log_pos (show (1 : ℝ) < T by linarith))
  obtain ⟨φ, r⟩ := N.w931005.w022064 (D := D)
  obtain ⟨_, e, b, -, O, F, -, w747348, w583709, w462446⟩ := (w530703 D).v761929 r Z.F Z.D
    (fun b => w748906 (P := P) a b ▸ fun φ _ m => w663332 (w990276.1 m φ)) B.1
  obtain ⟨st, w057762⟩ := w462446 Finset.univ (by simp)
  have R := O.w881442 M F Finset.univ
  have w507647 := F.w507647 Finset.univ
  have e1 : ∑ i, e i ∈ w103826 (w007793 P) a 1 := sum_mem fun i _ => w112414 (w747348 i).1 (w747348 i).2.2.1
  replace w583709 := w583709.1
  rw [Finset.sum_add_distrib, ← map_sum] at w583709
  generalize ∑ i, e i = E, N.A.w196953.v460018 e (v401834 D x ∘ e) Finset.univ = w at R w507647 st w057762 e1 w583709
  have w450000 : ∀ j, v401834 D x (κ j) = -κ j := fun j => w287471.1 (w357546.pos j).2.2.1
  obtain ⟨ε, f1, f2⟩ := N.A.w676138 M (τ := τ) w450000 (fun j => by
    have := (w357546.pos j).2.2.2
    rwa [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at this) w357546.w358304
  rw [← w357546.sum] at f1 f2
  have key : ∀ g, N.v298013 D g → g *ᵥ x = x → g *ᵥ h = h → g *ᵥ ∑ j, ε j = E := fun g u p q => by
    refine N.A.v584265 C Z.F Z.D ?_ e1 (Z.w095070 w586492 ?_) w583709
    · rw [mulVec_sum]
      exact sum_mem fun j _ => (Z.v585129 (by rw [← mulVec_smul, ← (f1 j).1, w638486 u, q]) (w357546.pos j).1).1
    · have := congrArg (g *ᵥ ·) f2
      simpa only [w638486 u, q, mulVec_zero, mulVec_sub, mulVec_add, ← w794291 u, p] using this
  have e0 := key 1 ⟨by simp, fun _ => by simp⟩ (one_mulVec _) (one_mulVec _)
  rw [one_mulVec] at e0
  rw [e0] at key
  have sq : ∀ v, v401834 D x v = -v → ⁅⁅v, x⁆, x⁆ = -v := fun v p => by
    rw [← lie_skew, ← lie_skew v, lie_neg, neg_neg]
    exact w936305.1 p
  have w374330 : v401834 D x (∑ j, κ j) = -∑ j, κ j := by simp only [map_sum, w450000, Finset.sum_neg_distrib]
  have e2 : E - v401834 D x E = ⁅∑ j, κ j, x⁆ := by
    rw [← e0, map_sum, ← Finset.sum_sub_distrib, sum_lie]
    exact Finset.sum_congr rfl fun j _ => (f1 j).2
  obtain rfl : w = (2 : ℝ) • ∑ j, κ j := by
    have w702372 := (R.w702372 M (w484307.2 R.top)).2
    have l1 := congrArg (v401834 D x) w702372
    have w079641 := sq _ w374330
    rw [C.lie, C.lie, M.fix, C.sq, ← lie_skew _ E] at l1
    rw [← e2, sub_lie, w702372, l1] at w079641
    rw [R.eq]
    linear_combination (norm := module) (-2 : ℝ) • w079641
  have G := gen Z B l R w507647 st w057762
  have w504903 : ∀ v, v ∈ ev ((2 : ℝ) • ∑ j, κ j) 2 ↔ ⁅∑ j, κ j, v⁆ = v := fun v => by
    rw [w484307, smul_lie, smul_right_inj (two_ne_zero' ℝ)]
  have p : (0 : ℝ) < T ^ (2 + (δ + n) + 1) := by positivity
  obtain ⟨m, ν, li, sp, w962180⟩ := w426365 B.1 l t ((N.A.w079525 M R w507647).2.2 ▸ G 2)
    (Submodule.smul_mem _ (-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) (w484307.2 R.top))
  rw [← hδ] at w962180
  have w351761 := (w544884 (w915505 B.1)).trans (w548571 l t)
  have t2 := pow_le_pow_left₀ zero_le_two t 2
  have nm : ∀ j, w283547 (ν j) ∈ ev _ 2 := fun j => sp.ge (Submodule.subset_span ⟨j, rfl⟩)
  have cn := fun j => (w052607 t t2 (w052607 t (w962180 j) w351761 (C.w374192 _)) (mul_nonneg (C.w374192 _) (C.w374192 _))).trans_lt
    ((pow_lt_pow_right₀ (by linarith) (by omega)).trans_eq (pow_mul (T : ℝ) (2 + (δ + n) + 1) 2))
  have w010739 : ∀ j, 𝐐[D, x] (w283547 (ν j)) (w283547 (ν j)) ≤ T ^ (2 * δ + 3 * n + 8 + 1 + 1) := fun j => by
    have d := w533347 t (i := 2 * δ + 3 * n + 8) ((w962180 j).trans (w487574 t (by omega))) ((w052607 t (w052607 t t2 (w977868 t p.le le_rfl) (sq_nonneg _))
      ((R.w745872 M).trans w351761) (C.w374192 _)).trans (w487574 t (by omega)))
    have := C.w639026 (w283547 (ν j) - (-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) • E) ((-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) • E)
    rw [sub_add_cancel, w857025, mul_pow, neg_sq] at this
    linarith [w533347 t d d]
  refine ⟨fun j => (Z.v585129 (f1 j).1 (w357546.pos j).1).2 fun z => (w357546.pos j).2.1 (neg_eq_zero.1 ?_), fun μ => ?_,
    ⟨w013419 B.1 R Z.F Z.D st li fun j => (N.A.w023949 M R p (nm j) (by linarith [cn j])).1, ⟨⟨B.1, (w925571 (w915505 B.1)).2 w374330⟩, ?_,
      by simpa only [Pi.one_apply, one_smul] using w357546.w692204 1, fun v => (w504903 v).symm.trans (SetLike.ext_iff.1 sp v)⟩,
        fun j => (w564210 _ _).trans_le ((w010739 j).trans (w487574 t (by omega)))⟩, fun α s0 u w780697 ⟨q, q0, w087246, d⟩ w991243 u4 => ?_⟩
  · rw [← sq _ (w450000 j), ← (f1 j).2, z, map_zero, sub_zero, zero_lie]
  · obtain ⟨S, s1, s2⟩ := G ⌈2 * μ⌉
    refine ⟨w283547 ⁻¹' S, fun v m => (w564210 _ _).trans_le ((s1 _ m).2.trans (w487574 t (by omega))), (N.A.w764759 w507647 μ).trans ?_⟩
    rw [s2, Set.image_preimage_eq_of_subset (f := w283547) fun v m => (s1 v m).1]
  · have w456038 := (w504903 E).1 (w484307.2 R.top)
    have w475049 := C.w545496 w374330 (w456038.trans (one_smul ℝ E).symm)
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
    show ⁅∑ j, κ j, ⁅∑ j, κ j, ⁅∑ j, κ j, x⁆⁆⁆ = ⁅∑ j, κ j, x⁆
    simp only [← e2, lie_sub, w456038, w475049, neg_one_smul, lie_neg, neg_neg]
  replace w991243 : w093127 α *ᵥ x = x := w991243
  have a1 := key _ u.1 w991243 u4
  have a2 : ∀ v, 𝐐[D, x] (v + w093127 α *ᵥ v) (v + w093127 α *ᵥ v) ≤ 4 * 𝐐[D, x] v v := fun v => by
    have := w187285 u.1 x v v
    rw [w991243] at this
    linarith [C.w639026 v (w093127 α *ᵥ v)]
  have a3 : w093127 α *ᵥ (2 : ℝ) • ∑ j, κ j = (2 : ℝ) • ∑ j, κ j := by rw [R.eq, mulVec_smul, w638486 u.1, ← w794291 u.1, w991243, a1]
  have w465394 : E ≠ 0 := fun z => (w357546.pos ⟨0, s0⟩).2.1 (neg_eq_zero.1 (by
    have w456038 := (w357546.pos ⟨0, s0⟩).2.2.2
    have w475049 := congrArg (⁅κ ⟨0, s0⟩, ·⁆) e2
    simp only [z, map_zero, sub_zero, lie_zero, sum_lie, lie_sum] at w475049
    replace w475049 := w475049.trans (Finset.sum_eq_single ⟨0, s0⟩ (fun j _ v => (w357546.w358304 ⟨0, s0⟩ j v.symm).2) (by simp))
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at w456038
    rw [← sq _ (w450000 _), ← show ⁅κ ⟨0, s0⟩, ⁅κ ⟨0, s0⟩, ⁅κ ⟨0, s0⟩, x⁆⁆⁆ = ⁅κ ⟨0, s0⟩, x⁆ from w456038, ← w475049, lie_zero, zero_lie]))
  obtain ⟨j⟩ : Nonempty (Fin m) := not_isEmpty_iff.1 fun _ => w465394 (by
    simpa only [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] using sp.le (w484307.2 R.top))
  obtain ⟨V, hV⟩ := add_mem (w675554 (c := q) ⟨q, rfl⟩ (w172850 (ν j))) (w627196 d (w172850 (ν j)))
  replace hV : w283547 V = (q : ℝ) • (w283547 (ν j) + w093127 α *ᵥ w283547 (ν j)) := hV.trans (smul_add _ _ _).symm
  have q' : (0 : ℝ) < q := Nat.cast_pos.2 q0
  have v1 : w283547 V ∈ ev ((2 : ℝ) • ∑ j, κ j) 2 := hV ▸ Submodule.smul_mem _ _ (add_mem (nm j) (w484307.2 (by
    rw [← mulVec_smul, ← w484307.1 (nm j), w638486 u.1, a3])))
  obtain ⟨v2, v3⟩ := N.A.w023949 M R (s := 2 * q * T ^ (2 + (δ + n) + 1)) (by positivity) v1 (by
    obtain ⟨z, hz⟩ : ∃ z, z = w283547 (ν j) - (-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) • E := ⟨_, rfl⟩
    have := cn j
    rw [← hz] at this
    rw [show w283547 V - _ = (q : ℝ) • (z + w093127 α *ᵥ z) by rw [hV, hz, mulVec_sub, mulVec_smul, a1]; module, w857025]
    nlinarith [mul_lt_mul_of_pos_left this (pow_pos q' 2),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (a2 z) (C.w374192 x)) (sq_nonneg (q : ℝ))])
  refine ⟨w013419 B.1 R Z.F Z.D st (ν := fun _ : Fin 1 => V) (linearIndependent_unique_iff.2 fun z => v3 w465394
    ((congrArg w283547 z).trans (map_zero (w059000 _)))) fun _ => v2, (0 : Fin 1), ?_, ?_⟩
  · show w093127 α *ᵥ w283547 V = w283547 V
    rw [hV, mulVec_smul, mulVec_add, mulVec_mulVec, ← w083786, w780697, show w093127 1 = 1 from w261683, one_mulVec, add_comm]
  have w490815 : w283547 V ∈ w103826 (w007793 P) a (- -1) := (Z.D _ _).2 fun z k => (C.symm _ _).trans (((N.A.w990507 M R w507647).2 0 z).1
    ((N.A.w549006 M R w507647).2 (st z k)) _ (N.A.w803856 (by norm_num) (w484307.1 v1)))
  have w269817 := w807418 Z w490815 fun i k => (Z.w938749 i none (by have := Z.z.1; omega)).trans_eq (by rw [Z.z.1, Z.z.2.1, sub_zero])
  have v6 : 𝐐[D, x] (w283547 V) (w283547 V) ≤ T ^ (2 * δ + 3 * n + 14) := by
    rw [hV, w857025]
    exact (w052607 t (pow_le_pow_left₀ q'.le (Nat.cast_le.2 w087246) 2) ((a2 _).trans (w052607 t (i := 2) (by linarith) (w010739 j) (C.w374192 _)))
      (C.w374192 _)).trans (w487574 t (by omega))
  rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity), inv_pow, le_inv_mul_iff₀ (by positivity)] at w269817
  refine le_trans ?_ (w269817.trans v6)
  rw [w564210]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_pow₀ (by linarith)) two_ne_zero) ((w130284 ((w530703 D).mem _ _ B.1)).w374192 _)

theorem w768983 : w476761 := fun _ _ => w357938

end w581521.w926680.U
