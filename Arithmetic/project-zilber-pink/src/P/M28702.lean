import P.M77653
import P.M64142

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.Z.v080436
open Matrix MvPolynomial Filter Topology w581521.w063846 w581521.H w581521.L w581521.w234091
open w810138 (w478944)
open w810138.F (v343061 w340002)
open w581521.v783488 (w122178)
open w581521.w964983 (w731612)
variable {M : ℕ} {D : w063846} (C : D.v410370) (c₁ : Fin (C.r 3)) (T : Finset (Fin (C.r 3))) (c₀ : Fin (C.r M))

theorem w167232 (O : ValuationSubring ℂ) {a b : ℕ} (d : a ∣ b) (h : O.valuation (b : ℂ) = 1) : O.valuation (a : ℂ) = 1 := by
  obtain ⟨c, rfl⟩ := d
  rw [Nat.cast_mul, map_mul] at h
  exact ((O.valuation_le_one_iff _).2 (natCast_mem O a)).antisymm
    (h.ge.trans (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (natCast_mem O c))))
theorem w372730 (O : ValuationSubring ℂ) {κ : Type} [Finite κ] {u : κ → ℂ} (h : u ≠ 0) : ∃ a, u a ≠ 0 ∧ ∀ i, u i / u a ∈ O := by
  obtain ⟨b, w277002⟩ := Function.ne_iff.1 h
  haveI : Nonempty κ := ⟨b⟩
  obtain ⟨a, e⟩ := Finite.exists_max fun i => O.valuation (u i)
  have p := (zero_lt_iff.2 (O.valuation.ne_zero_iff.2 w277002)).trans_le (e b)
  exact ⟨a, O.valuation.ne_zero_iff.1 p.ne', fun i => (O.valuation_le_one_iff _).1 (by
    rw [map_div₀]; exact (div_le_one₀ p).2 (e i))⟩

def w732858 : Set (Option (Fin (C.r 3)) ⊕ Fin 2 × Fin (C.r M) → ℂ) := {e | ∃ x ∈ D.X, ∃ γ : Fin 2 → w473129 D.n,
  γ 1 * (γ 0)⁻¹ ∉ D.w499190 M ∧ C.θ 3 x c₁ ≠ 0 ∧ (fun i => e (.inl (some i))) = v343061 (C.θ 3) c₁ x ∧
  e (.inl none) * ∏ i ∈ T, e (.inl (some i)) = 1 ∧ ∀ s, γ s ∈ D.w499190 3 ∧ C.θ M (v089970 (γ s) x) c₀ ≠ 0 ∧
    (fun i => e (.inr (s, i))) = v343061 (C.θ M) c₀ (v089970 (γ s) x)}
variable {C c₁ T c₀} (M0 : 0 < M) (w654583 : 3 ∣ M)
include M0 w654583
theorem w335586 {e} (h : e ∈ w732858 C c₁ T c₀) : ∃ b, e (.inr (1, b)) - e (.inr (0, b)) ≠ 0 := by
  obtain ⟨x, m, γ, n, -, -, -, a⟩ := h
  by_contra! k
  obtain ⟨β, b, e⟩ := ((C.base M M0 w654583).1.sep _ (w308752 (a 0).1 m) _ (w308752 (a 1).1 m)).1 (w416847 (a 0).2.1 (a 1).2.1 fun b =>
    (congrFun (a 1).2.2 b).symm.trans ((sub_eq_zero.1 (k b)).trans (congrFun (a 0).2.2 b)))
  have := congrArg Subtype.val (w964983.P.v456095 w229411 dvd_rfl m ⟨(γ 1)⁻¹ * (β * γ 0), mul_mem (inv_mem (a 1).1)
    (mul_mem (w912113 w654583 b) (a 0).1)⟩ (by rw [w964983.P.w963817, w964983.P.w963817, ← e, w303234]))
  rw [inv_mul_eq_one.1 this, mul_inv_cancel_right] at n
  exact n b
theorem w143688 (σ : ℂ ≃+* ℂ) (h : ∀ a ∈ w340002, σ a = a) : ∀ e ∈ w732858 C c₁ T c₀, (fun j => σ (e j)) ∈ w732858 C c₁ T c₀ := by
  rintro e ⟨x, m, γ, n, n1, e1, e2, a⟩
  have ex := C.ex M σ M0 w654583 (h _ (w392296 C M0 w654583))
  obtain ⟨x', u, w456038, w475049⟩ := ex.1 x m
  have j := (C.ex 3 σ three_pos dvd_rfl (h _ (w392296 C three_pos dvd_rfl))).2 _ _ _ w456038 (C.wf _ _ _ _ w456038).2.2.1
  have k : ∀ s, ∃ β ∈ D.w499190 3, w217210 M (γ s).1 β.1 ∧ w810138.F.v089376 D.X (C.θ M) σ (v089970 (γ s) x) (v089970 β x') := fun s => by
    obtain ⟨z, v, l1, w079641⟩ := ex.1 _ (w308752 (a s).1 m)
    obtain ⟨β, b, rfl, l⟩ := (w964141 C).v481252 w456038 (a s).1 l1
    have := w917721 (w125699 (w587449 w079641 w608540)) (w917721 (l M M0) (w587449 w608540 w475049))
    rw [one_mul, mul_one] at this
    exact ⟨β, b, this, ex.2 _ _ _ l1 w079641⟩
  choose β w747348 w583709 w462446 using k
  exact ⟨x', j.2.1, β, fun w => n ((w257436 (a 1).1 (a 0).1).2 (w917721 (w583709 1) (w917721 ((w257436 (w747348 1) (w747348 0)).1 w)
    (w125699 (w583709 0))))), (w949594 j _).2 n1, _root_.funext fun i => (congrArg σ (congrFun e1 i)).trans (w217535 j _ i),
    by rw [← map_prod σ, ← map_mul, e2, map_one], fun s => ⟨w747348 s, (w949594 (w462446 s) _).2 (a s).2.1,
      _root_.funext fun i => (congrArg σ (congrFun (a s).2.2 i)).trans (w217535 (w462446 s) _ i)⟩⟩
theorem w557037 (c : w122178 D) (hT : T ∈ C.𝒯 3) : IsClosed (w732858 C c₁ T c₀) := by
  refine isClosed_iff_ultrafilter.2 fun z 𝒰 le hE => ?_
  obtain ⟨p, hp⟩ := Eventually.choice (l := 𝒰.toFilter) (r := fun (e : Option (Fin (C.r 3)) ⊕ Fin 2 × Fin (C.r M) → ℂ)
    (p : w295602 D.n ℝ × (Fin 2 → w473129 D.n)) => p.1 ∈ D.X ∧
    p.2 1 * (p.2 0)⁻¹ ∉ D.w499190 M ∧ C.θ 3 p.1 c₁ ≠ 0 ∧ (fun i => e (Sum.inl (some i))) = v343061 (C.θ 3) c₁ p.1 ∧
    e (.inl none) * ∏ i ∈ T, e (.inl (some i)) = 1 ∧ ∀ s, p.2 s ∈ D.w499190 3 ∧ C.θ M (v089970 (p.2 s) p.1) c₀ ≠ 0 ∧
      (fun i => e (.inr (s, i))) = v343061 (C.θ M) c₀ (v089970 (p.2 s) p.1))
    (Eventually.mono (f := 𝒰.toFilter) (p := fun e => e ∈ w732858 C c₁ T c₀) hE fun e he => by
      obtain ⟨x, m, γ, a⟩ := he
      exact ⟨(x, γ), m, a⟩)
  have t := tendsto_pi_nhds.1 (tendsto_id'.2 le)
  have e2 : z (.inl none) * ∏ i ∈ T, z (.inl (some i)) = 1 := tendsto_nhds_unique_of_eventuallyEq
    ((t _).mul (tendsto_finset_prod T fun i _ => t _)) tendsto_const_nhds (hp.mono fun _ a => a.2.2.2.2.1)
  obtain ⟨g, y, w223984, y2, w501625, w822701, w372155⟩ := w860588 c (w462446 C) three_pos 𝒰 (z := fun e => (p e).1) (hp.mono fun _ a => ⟨a.1, a.2.2.1⟩)
    ((tendsto_pi_nhds.2 fun i => t (.inl (some i))).congr' (hp.mono fun _ a => a.2.2.2.1)) hT (right_ne_zero_of_mul_eq_one e2)
  choose β w747348 w583709 using fun s => v500975 M0 𝒰 (g := fun e => (p e).2 s * (g e)⁻¹)
    ((hp.and y2).mono fun _ a => mul_mem (a.1.2.2.2.2.2 s).1 (inv_mem a.2))
  refine ⟨y, w223984, β, fun w => ?_, w822701, w372155.symm, e2, fun s => ⟨w747348 s, (w063876 c (C.base M M0 w654583).1 (w308752 (w747348 s) w223984)
    (w269347 (w747348 s) w501625) (x := fun e => v089970 ((p e).2 s) (p e).1) ((hp.and (w583709 s)).mono fun e a => ⟨(a.1.2.2.2.2.2 s).2.1, ?_⟩)
    ((tendsto_pi_nhds.2 fun i => t (.inr (s, i))).congr' (hp.mono fun _ a => (a.2.2.2.2.2 s).2.2))).imp_right Eq.symm⟩⟩
  · obtain ⟨e, a, a0, a1⟩ := (hp.and ((w583709 0).and (w583709 1))).exists
    refine a.2.1 ?_
    convert mul_mem (mul_mem (inv_mem a1) w) a0 using 1
    group
  · have := w031811 (C.base M M0 w654583).1 a.2 (w308752 (a.1.2.2.2.2.2 s).1 a.1.1)
    rwa [← w964983.P.w963817, show β s * ((p e).2 s * (g e)⁻¹)⁻¹ * (p e).2 s = β s * g e by group, w964983.P.w963817] at this
theorem w650851 (cn : w731612) (c : w122178 D) : ∀ e ∈ w732858 C c₁ T c₀, ∃ h, eval e h ≠ 0 ∧
    ∀ z, w065886 (w732858 C c₁ T c₀) z → eval z h ≠ 0 → z ∈ w732858 C c₁ T c₀ := fun e he => by
  have B := (C.base M M0 w654583).1
  obtain ⟨b, hb⟩ := w335586 M0 w654583 he
  obtain ⟨x, m, γ, -, -, -, -, a⟩ := he
  choose S s1 s2 using fun s => B.model.w344779 _ (w308752 (a s).1 m)
  refine ⟨(∏ s, ∏ i ∈ S s, MvPolynomial.X (.inr (s, i))) * (MvPolynomial.X (.inr (1, b)) - MvPolynomial.X (.inr (0, b))),
    ?_, fun z hz h => ?_⟩
  · simp only [map_mul, map_prod, map_sub, eval_X]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun s _ => Finset.prod_ne_zero_iff.2 fun i w =>
      (congrFun (a s).2.2 i).trans_ne (div_ne_zero (Finset.prod_ne_zero_iff.1 (s2 s) i w) (a s).2.1)) hb
  simp only [map_mul, map_prod, map_sub, eval_X] at h
  have o : z (.inl (some c₁)) = 1 := by
    simpa only [eval_X, map_one] using hz.eq (MvPolynomial.X (.inl (some c₁))) 1 fun e ⟨x, _, _, _, n, w, _⟩ => by
      rw [eval_X, map_one]; exact (congrFun w c₁).trans (div_self n)
  have e2 : z (.inl none) * ∏ i ∈ T, z (.inl (some i)) = 1 := by
    simpa only [map_mul, map_prod, eval_X, map_one] using hz.eq (MvPolynomial.X (.inl none) *
      ∏ i ∈ T, MvPolynomial.X (.inl (some i))) 1 fun e ⟨x, _, _, _, _, _, w, _⟩ => by
        simpa only [map_mul, map_prod, eval_X, map_one] using w
  have k : ∀ s, ∃ y ∈ D.X, C.θ M y c₀ ≠ 0 ∧ (fun i => z (.inr (s, i))) = v343061 (C.θ M) c₀ y ∧
      (fun i => z (.inl (some i))) = v343061 (C.θ 3) c₁ y := fun s => by
    obtain ⟨y, w223984, y2, w501625⟩ := w530983 B (hz.map (fun i => .inr (s, i)) fun e ⟨x, m, γ, _, _, _, _, a⟩ =>
      ⟨_, w308752 (a s).1 m, (a s).2⟩) ⟨_, s1 s, Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h) s (Finset.mem_univ _)⟩
    exact ⟨y, w223984, y2, w501625, (w638825 cn c w597340 (fun γ g => ⟨γ, w912113 w654583 g, (one_mul _).trans (mul_one _).symm⟩) C M0 w654583
      (hz.map (Sum.elim (fun i => .inr (s, i)) fun i => .inl (some i)) fun e ⟨x, m, γ, _, _, w, _, a⟩ =>
        ⟨_, w308752 (a s).1 m, (a s).2.1, (a s).2.2, w.trans ((congrArg _ (w129485 _)).trans
          (w849590 (w031811 (w462446 C) (a s).1 m))).symm⟩) w223984 y2 w501625).trans (congrArg _ (w129485 y))⟩
  choose y w223984 y2 w501625 w822701 using k
  have n : ∀ s, C.θ 3 (y s) c₁ ≠ 0 := fun s => (div_ne_zero_iff.1 (((congrFun (w822701 s) c₁).symm.trans o).trans_ne one_ne_zero)).1
  choose β w747348 w583709 using fun s => ((w462446 C).sep _ (w223984 0) _ (w223984 s)).1 (w416847 (n 0) (n s) (congrFun ((w822701 s).symm.trans (w822701 0))))
  refine ⟨y 0, w223984 0, β, fun w => right_ne_zero_of_mul h (sub_eq_zero.2 ?_), n 0, w822701 0, e2, fun s =>
    ⟨w747348 s, by rw [← w583709]; exact ⟨y2 s, w501625 s⟩⟩⟩
  have := w849590 (c₀ := c₀) (w031811 B w (w308752 (w747348 0) (w223984 0)))
  rw [← w964983.P.w963817, inv_mul_cancel_right, ← w583709, ← w583709, ← w501625, ← w501625] at this
  exact congrFun this b
omit M0 w654583

theorem w187008 (cn : w731612) (ch : v783488.w832119) (w807418 : w277387) (w770535 : w825476) : w098449 := by
  intro D C M M0 w654583
  obtain ⟨c, -⟩ := ch D
  choose N w314287 hN using fun t : Fin (C.r 3) × C.𝒯 3 × Fin (C.r M) => w770535 _ _ (w732858 C t.1 t.2.1.1 t.2.2)
    (fun b => MvPolynomial.X (.inr (1, b)) - MvPolynomial.X (.inr (0, b))) (w143688 M0 w654583) fun z hz => by
      simpa only [map_sub, aeval_X] using w335586 M0 w654583 ((w807418 _).2 _ (w557037 M0 w654583 c t.2.1.2) (w650851 M0 w654583 cn c) hz)
  refine ⟨∏ t, N t, Finset.prod_pos fun t _ => w314287 t, fun x m γ g O c₀ v nb n n' h => by_contra fun w => ?_⟩
  obtain ⟨c₁, w456038, w475049⟩ := w372730 O ((w462446 C).model.ne x m)
  obtain ⟨T, hT, w303567⟩ : ∃ T ∈ C.𝒯 3, 1 ≤ O.valuation (∏ i ∈ T, C.θ 3 x i / C.θ 3 x c₁) := by
    by_contra! k
    exact nb ⟨c₁, w475049, w456038, k⟩
  obtain ⟨b, hb⟩ := hN (c₁, ⟨T, hT⟩, c₀) O (w167232 O (Finset.dvd_prod_of_mem _ (Finset.mem_univ _)) v)
    (Sum.elim (fun o => o.elim (∏ i ∈ T, C.θ 3 x i / C.θ 3 x c₁)⁻¹ (v343061 (C.θ 3) c₁ x))
      fun p => v343061 (C.θ M) c₀ (![x, v089970 γ x] p.1) p.2)
    ⟨x, m, ![1, γ], fun a => w (by simpa using a), w456038, rfl,
      inv_mul_cancel₀ (O.valuation.ne_zero_iff.1 (zero_lt_one.trans_le w303567).ne'), Fin.forall_fin_two.2
        ⟨⟨one_mem _, (congrArg (C.θ M · c₀) (w964983.P.v834731 x)).trans_ne n, 
          congrArg (v343061 (C.θ M) c₀) (w964983.P.v834731 x).symm⟩, g, n', rfl⟩⟩ (by
      rintro ((_ | i) | ⟨s, i⟩)
      · exact (O.valuation_le_one_iff _).1 ((map_inv₀ _ _).trans_le (inv_le_one_of_one_le₀ w303567))
      · exact w475049 i
      · revert s
        exact Fin.forall_fin_two.2 ⟨(h i).1, Set.mem_of_eq_of_mem (sub_add_cancel _ _).symm
          (add_mem ((O.valuation_le_one_iff _).1 (h i).2.le) (h i).1)⟩)
  rw [map_sub (aeval _), aeval_X, aeval_X] at hb
  exact (h b).2.ne hb

end w581521.Z.v080436
