import P.M63128
import P.M11445

section

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open w357961 w357961.w075803 w903466 w357961.w560388 w357961.w080701

namespace w439130.w906888.w565755.w569116.w292320

section Omega
variable {p m : ℕ} [Fact p.Prime] {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ)

private theorem w568623 {n : w816164 Ω} {y : Ω.F} (h : n.w746031 y) (D : ℕ) (t : (w702044 p)ˣ) :
    w287216 (n.tor p D t) • y = y :=
  w963078 fun a => w816164.w522434 (h a) _

theorem w338355 {M : w322504.{0} (w702044 p)} {φ : Ω.tov747052.Hom M.tov747052} (h : w322504.w289513 φ) (D : ℕ)
    (x : v608917 p) (y : Ω.F) :
    w169362 h (w287216 (w472139 X.w284285 D x) • y) =
        w287216 (w472139 (fun z => (X.w284285 z).map h) D x) • w169362 h y := by
  rw [w166058]
  congr 2
  rw [w472139, w472139, map_list_prod, List.map_ofFn]
  exact congrArg (fun f => (List.ofFn f).prod) (funext fun j => w963566 X.w284285 D h _ _)

private theorem w914799 (hp : p ≠ 2) : WittVector.teichmuller p (-1 : w702044 p) = -1 := by
  have sq : WittVector.teichmuller p (-1 : w702044 p) * WittVector.teichmuller p (-1 : w702044 p) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  have h2 : (WittVector.teichmuller p (-1 : w702044 p) - 1) *
      (WittVector.teichmuller p (-1 : w702044 p) + 1) = 0 := by
    rw [mul_add, sub_mul, sub_mul, sq]; ring
  rcases mul_eq_zero.1 h2 with h | h
  · exfalso
    have c := congrArg (fun x : v608917 p => x.coeff 0) (sub_eq_zero.1 h)
    simp only [WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero] at c
    have two : (2 : w702044 p) = 0 := by linear_combination -c
    have w352388 : ((2 : ℕ) : w702044 p) = 0 := by exact_mod_cast two
    rw [CharP.cast_eq_zero_iff (w702044 p) p] at w352388
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 w352388)
  · exact eq_neg_of_add_eq_zero_left h

theorem w782276 (hp : p ≠ 2) (t : w702044 p) :
    WittVector.teichmuller p (-t) = -WittVector.teichmuller p t := by
  rw [← neg_one_mul, map_mul, w914799 hp, neg_one_mul]

theorem w010179 (D k : ℕ) (t : w702044 p) : w945090 (D + k) t ^ p ^ k = w945090 D t := by
  apply (iterateFrobeniusEquiv (w702044 p) p D).injective
  rw [w945090, w945090, RingEquiv.apply_symm_apply, iterateFrobeniusEquiv_apply,
      iterateFrobenius_def,
    ← pow_mul, ← pow_add, add_comm k D, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply,
    RingEquiv.apply_symm_apply]

theorem w749360 (D : ℕ) (t : w702044 p) : w945090 D t ^ p ^ D = t := by
  rw [w945090, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply, RingEquiv.apply_symm_apply]

theorem w530133 (D : ℕ) (t : w702044 p) :
    w472139 X.w284285 D (WittVector.teichmuller p (w945090 (D + m) t)) =
            w506758 X.w284285 D 1 (w945090 D t) := by
  rw [w472139, List.ofFn_succ, List.prod_cons, List.prod_eq_one, mul_one]
  · simp only [Fin.val_zero, pow_zero, WittVector.teichmuller_coeff_zero, Nat.add_sub_cancel,
        Nat.sub_zero,
      w010179]
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    rw [Fin.val_succ, WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos _),
      zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), w229724]

theorem w917884 (D : ℕ) (τ : w702044 p) :
    X.w857491 D [((2⁻¹ : ZMod (p ^ (m + 1))) • v663444 1, τ), (-((2⁻¹ : ZMod (p ^ (m + 1))) • v663444 1), -τ)] =
      w287216 (w506758 X.w284285 D 1 τ) • X.ζ (v657442 (v663444 0)) := by
  rw [w248723.w388491, one_mul, w248723.w857491, w248723.w942977]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

theorem w769570 (D : ℕ) (t : (w702044 p)ˣ) :
    X.w857491 D [(v663444 1, (t : w702044 p))] = w287216 ((X.w110838 0).tor p D t)⁻¹ • X.ζ (v657442 (v663444 0 + v663444 1)) := by
  have hk : (X.w110838 0).w746031 (X.w110838 0).up := (X.w929397 _ _).1
  rw [w248723.w857491, w248723.w942977]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [w248723.w868153, dite_eq_right t.ne_zero]
  simp only [Units.mk0_val, mul_smul]
  rw [← X.w778701, w568623 hk, X.w778701, X.w217645 _ (.inl (Submodule.fg_span_singleton _)), w650187,
      w892202]
  congr 3
  simp

private theorem w515440 {k : ℕ} {x y z : ZMod (p ^ k)} (h : x - y - z = 0) :
    (p : v608917 p) ^ k ∣ (x.val : v608917 p) - y.val - z.val := by
  have hz : (((x.val : ℤ) - y.val - z.val : ℤ) : ZMod (p ^ k)) = 0 := by
    push_cast
    simpa only [ZMod.natCast_val, ZMod.cast_id', id] using h
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ k)).1 hz
  refine ⟨(c : v608917 p), ?_⟩
  have e := congrArg (Int.cast : ℤ → v608917 p) hc
  push_cast at e
  exact e

theorem w711456 (hp : p ≠ 2) (t : w702044 p) :
    (w658767 [((2⁻¹ : ZMod (p ^ (m + 1))) • (v663444 1 : w617383 p m), t),
        (-((2⁻¹ : ZMod (p ^ (m + 1))) • v663444 1), -t)]).v341837
      (m + 1) (w658767 [((v663444 1 : w617383 p m), t)]) := by
  have two : (2 : ZMod (p ^ (m + 1))) * 2⁻¹ = 1 := by
    have w073250 : Nat.Coprime 2 (p ^ (m + 1)) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two Fact.out).2 (Ne.symm hp))
    exact ZMod.mul_inv_of_unit _ (ZMod.unitOfCoprime 2 w073250).isUnit
  intro l
  simp only [w658767, w018176, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, Finsupp.mapRange_apply,
        smul_eq_mul,
    w782276 hp, neg_mul]
  have d := w515440 (p := p) (x := ((2⁻¹ : ZMod (p ^ (m + 1))) • v663444 1 : w617383 p m) l)
    (y := (-((2⁻¹ : ZMod (p ^ (m + 1))) • v663444 1) : w617383 p m) l) (z := (v663444 1 : w617383 p m) l) (by
      simp only [Finsupp.smul_apply, Finsupp.coe_neg, Pi.neg_apply, smul_eq_mul, sub_neg_eq_add]
      linear_combination (v663444 1 : w617383 p m) l * two)
  convert dvd_mul_of_dvd_right d (WittVector.teichmuller p t) using 1
  simp only [Finsupp.smul_apply, smul_eq_mul]
  ring

omit [Fact p.Prime] in
private theorem w801080 {u v : w617383 p m} {i : ℕ} (hu : u i = 1) (w573381 : v i = 0) :
    v657442 u ⊓ v657442 v = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro x ⟨hx, hx'⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hx'
  have e := congrArg (· i) hd
  simp only [Finsupp.smul_apply, hu, w573381, smul_eq_mul, mul_zero, mul_one] at e
  rw [← e, zero_smul]

private theorem w470989 {u v : w617383 p m} {i : ℕ} (hu : u i = 1) (w573381 : v i = 0) :
    X.ζ (v657442 u ⊔ v657442 v) = X.ζ (v657442 u) ⊞₂ X.ζ (v657442 v) := by
  rw [X.w727006.mod _ _ (.inl (Submodule.fg_span_singleton _)) (.inl (Submodule.fg_span_singleton _)),
    w801080 hu w573381, X.w727006.bot, w360789]

theorem w198103 {a b : ℕ} (h : a ≠ b) (s : ZMod (p ^ (m + 1))) :
    w912045.w389865 X a b s = X.ζ (v657442 (v663444 a + s • v663444 b)) ⊞₂ X.ζ
        (v657442 ((p : ZMod (p ^ (m + 1))) • v663444 b)) := by
  rw [w912045.w389865, w353116, pow_zero, one_smul, zero_add, pow_one,
      ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1)))]
  exact w470989 X (i := a) (by simp [h.symm]) (by simp [h.symm])

private theorem w565185 {a b : ℕ} (h : a ≠ b) :
    w912045.v229546 X a b ((0 : w702044 p) : OnePoint (w702044 p)) =
    w912045.w389865 X a b 0 ⊞₂ (w912045.w479769 X a b).up := by
  obtain ⟨g, h₀, h₁⟩ := w002594 (p := p) (m := m) h
  have fib := X.w727006.w445052 g 0
  rw [w912045.w077249 h₀ h₁, w912045.w077249 h₀ h₁, h₀, h₁, ZMod.val_zero,
      Nat.cast_zero, w661912,
    ← w912045.w571124 X h] at fib
  have zero : v343061 (K := w702044 p) p ((0 : ZMod p) : OnePoint (ZMod p)) = (0 : w702044 p) :=
    congrArg OnePoint.some (map_zero (algebraMap (ZMod p) (w702044 p)))
  rwa [zero] at fib

theorem w660138 : w912045.v004607 X 0 1 ((0 : w702044 p) : OnePoint (w702044 p)) =
    X.ζ (v657442 (v663444 0)) ⊞₂ X.ζ (v657442 ((p : ZMod (p ^ (m + 1))) • v663444 1)) := by
  have e := (w912045.w479769 X 0 1).w224517.v193183 (w912045.w937054 X zero_ne_one _)
    (w912045.w658200 X zero_ne_one 0)
        ((w912045.w614159 X zero_ne_one _).symm.trans (w565185 X zero_ne_one))
  rw [e, w198103 X zero_ne_one, zero_smul, add_zero]

omit [Fact p.Prime] in
private theorem w012535 : (w353116 0 0 1 1 : w943200 p m) = w353116 0 1 0 1 := by
  have key : ∀ a b : ℕ, (w353116 0 a b 1 : w943200 p m) ≤ w353116 0 b a 1 := fun a b => by
    simp only [w353116, pow_zero, one_smul, zero_add, pow_one]
    have e : (v663444 a + v663444 b : w617383 p m) = v663444 b + v663444 a := add_comm _ _
    have hm : (p • v663444 b : w617383 p m) = p • (v663444 b + v663444 a) + -(p • v663444 a) := by rw [smul_add]; abel
    refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_sup_left
      (e ▸ Submodule.mem_span_singleton_self _)))
      ((Submodule.span_singleton_le_iff_mem _ _).2 (hm ▸ Submodule.add_mem _
        (Submodule.mem_sup_left (nsmul_mem (Submodule.mem_span_singleton_self _) p))
        (Submodule.mem_sup_right (neg_mem (Submodule.mem_span_singleton_self _)))))
  exact le_antisymm (key 0 1) (key 1 0)

private theorem w630301 : w912045.w389865 X 0 1 1 = w912045.w389865 X 1 0 1 := by
  rw [w912045.w389865, w912045.w389865, w012535]

private theorem w236968 : w912045.v229546 X 0 1 ∞ =
    w912045.v229546 X 1 0 ((0 : w702044 p) : OnePoint (w702044 p)) := by
  classical
  let γ : GL (Fin 2) (w702044 p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp)
  have e₀ : γ • ((0 : w702044 p) : OnePoint (w702044 p)) = ∞ := by simp [γ, OnePoint.smul_some_eq_ite]
  have e₁ : γ • ((1 : w702044 p) : OnePoint (w702044 p)) = (1 : w702044 p) := by
    simp [γ, OnePoint.smul_some_eq_ite]
  have e : γ • (∞ : OnePoint (w702044 p)) = (0 : w702044 p) := by simp [γ, OnePoint.smul_infty_eq_ite]
  have nodes : (w592841 p).image (γ • ·) = w592841 p := by
    simp only [w592841, Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [w912045.v229546, w912045.v229546, w912045.w255853, w912045.w255853,
    ← w678198 p _ (w741632 _ _ _) ∞ γ, nodes, e]
  refine w771558 p _ _ _ _ (w912045.w982257.2 ⟨?_, ?_, ?_⟩)
  · rw [inv_smul_eq_iff.2 e.symm, w912045.w044821, w912045.w307307]
  · rw [inv_smul_eq_iff.2 e₁.symm, w912045.w436195, w912045.w436195, w630301]
  · rw [inv_smul_eq_iff.2 e₀.symm, w912045.w307307, w912045.w044821]

theorem w175757 : w912045.v004607 X 0 1 ∞ =
    X.ζ (v657442 (v663444 1)) ⊞₂ X.ζ (v657442 ((p : ZMod (p ^ (m + 1))) • v663444 0)) := by
  have w573381 : w912045.w479769 X 1 0 = w912045.w479769 X 0 1 := by
    simp only [w912045.w479769, w912045.w392221, add_comm]
  have keep := w912045.w658200 X one_ne_zero 0
  have w169351 := w565185 X one_ne_zero
  rw [w573381] at keep w169351
  have e := (w912045.w479769 X 0 1).w224517.v193183 (w912045.w937054 X zero_ne_one _) keep
    ((w912045.w614159 X zero_ne_one _).symm.trans ((w236968 X).trans w169351))
  rw [e, w198103 X one_ne_zero, zero_smul, add_zero]

private theorem w098385 {n : w816164 Ω} {y : Ω.F} (h : n.w746031 y) (D : ℕ) (t : (w702044 p)ˣ) :
    w287216 (n.tor p D t)⁻¹ • y = y := by
  rw [map_inv, inv_smul_eq_iff, w568623 h]

theorem w539500 (hp : p ≠ 2) (hX : w560354 X) (t : (w702044 p)ˣ) :
    w775657 p (fun D => w287216 (w472139 X.w284285 D
        (WittVector.teichmuller p (w945090 (D + m) (t : w702044 p)))) •
        X.ζ (v657442 (v663444 0)) ⊞₂ X.ζ (v657442 ((p : ZMod (p ^ (m + 1))) • v663444 1)))
            (w912045.v004607 X 0 1 (t : w702044 p)) := by
  have w892758 : (X.w110838 0).w746031 (X.ζ (v657442 ((p : ZMod (p ^ (m + 1))) • v663444 1))) := by
    rw [← X.w571133]
    exact X.w147110 0 (.inl (Submodule.fg_span_singleton _))
      ((Submodule.span_singleton_le_iff_mem _ _).2 (w705900.2 (by simp)))
  obtain ⟨c, hc⟩ := hX [((2⁻¹ : ZMod (p ^ (m + 1))) • (v663444 1 : w617383 p m), (t : w702044 p)),
    (-((2⁻¹ : ZMod (p ^ (m + 1))) • v663444 1), -(t : w702044 p))] [((v663444 1 : w617383 p m), (t : w702044 p))] (by simp)
        (by simp)
    (w711456 hp t)
  refine ⟨c + 3, hc.mono fun D hD => ?_⟩
  have w305471 := w886048 (w912045.w816860 X 0) (w912045.w684561 X zero_ne_one) D
      (w717125 D t)
  have e : ((w717125 D t : (w702044 p)ˣ) : w702044 p) = w945090 D t := rfl
  have hR : w287216 ((X.w110838 0).tor p D (w717125 D t))⁻¹ • w912045.w389865 X 0 1 1 =
      X.w857491 D [((v663444 1 : w617383 p m), ((w717125 D t : (w702044 p)ˣ) : w702044 p))] ⊞₂ X.ζ
          (v657442 ((p : ZMod (p ^ (m + 1))) • v663444 1)) := by
    rw [w198103 X zero_ne_one, one_smul, w033884.w658576, w098385 w892758, w769570]
  rw [e, w749360, hR] at w305471
  have hw : X.w857491 D (w270168 D [((2⁻¹ : ZMod (p ^ (m + 1))) • (v663444 1 : w617383 p m), (t : w702044 p)),
      (-((2⁻¹ : ZMod (p ^ (m + 1))) • v663444 1), -(t : w702044 p))]) =
      w287216 (w472139 X.w284285 D (WittVector.teichmuller p (w945090 (D + m) (t : w702044 p)))) • X.ζ
          (v657442 (v663444 0)) := by
    rw [w530133, ← w917884]
    simp [w270168, w945090]
  rw [hw] at hD
  have key := (hD.box (w623087.v419109 (X.ζ (v657442 ((p : ZMod (p ^ (m + 1))) • v663444 1))) le_rfl)).trans
      w305471.symm
  refine key.mono (le_of_eq ?_)
  simp only [add_zero, add_div]

end Omega
end w439130.w906888.w565755.w569116.w292320

end

end

section

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open w357961 w357961.w075803 w903466 w357961.w560388 w357961.w080701

namespace w439130.w906888.w565755.w569116.w235018

section Omega
variable {p m : ℕ} [Fact p.Prime] {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ)

abbrev w482450 : w080701.w250134 p Ω :=
  v090231 p (w592841 p) (w741632 (X.w110838 0).up (w912045.w389865 X 0 1 1) (X.w110838 0).w807418)

theorem w406790 (s : OnePoint (w702044 p)) : (w482450 X).v892529 s = w912045.v004607 X 0 1 s := w865830 p _ _ s

private theorem w193853 : (w592841 p).card = 3 := by
  classical
  simp [w592841]

private theorem w267378 (f : OnePoint (w702044 p) → ℝ) :
    ∑ v ∈ w592841 p, f v = f ((0 : w702044 p) : OnePoint (w702044 p)) + f
        ((1 : w702044 p) : OnePoint (w702044 p)) + f ∞ := by
  classical
  simp [w592841, Finset.sum_insert, add_assoc]

theorem w081006 (t : w702044 p) (w846707 : t ≠ 0) (w038255 : t ≠ 1) :
    w225675 (w482450 X) ^ 2 ≤ (w482450 X).v748064 (t : w702044 p) ((w482450 X).v892529 (t : w702044 p)) := by
  have hs : ((t : w702044 p) : OnePoint (w702044 p)) ∉ w592841 p := by simp [w592841, w846707, w038255]
  have := w054824 p (w592841 p) (w741632 (X.w110838 0).up (w912045.w389865 X 0 1 1) (X.w110838 0).w807418)
      (by rw [w193853]; norm_num)
    hs 1 (by rw [w193853]; norm_num) one_ne_zero (w482450 X)
  rw [w206583, NNReal.coe_one, div_one, inv_one, one_smul, ← w865830] at this
  exact this

private theorem w697611 :
    (w482450 X).v748064 ((0 : w702044 p) : OnePoint (w702044 p)) (X.w110838 0).up + (w482450 X).v748064
        ((1 : w702044 p) : OnePoint (w702044 p))
        (w912045.w389865 X 0 1 1) + (w482450 X).v748064 ∞ (X.w110838 0).w807418 - (w482450 X).v201174 =
            w225675 (w482450 X) ^ 2 := by
  have H := (w518792 p (w592841 p) (w741632 (X.w110838 0).up (w912045.w389865 X 0 1 1) (X.w110838 0).w807418)).eq
  rw [w904492.w628217.w943908, w267378, w912045.w307307, w912045.w436195,
      w912045.w044821] at H
  exact H

private theorem w958634 :
    (w482450 X).v748064 ((1 : w702044 p) : OnePoint (w702044 p)) (w912045.w389865 X 0 1 1) ≤ w225675 (w482450 X) ^ 2 := by
  have h := w904492.w628217.w863831 (w482450 X) ((1 : w702044 p) : OnePoint (w702044 p)) (w912045.w389865 X 0 1 1)
  have fib : (w482450 X).v892529 ((1 : w702044 p) : OnePoint (w702044 p)) = w912045.w389865 X 0 1 1 := by
    rw [w406790]; exact w912045.w684561 X zero_ne_one
  have n := w904492.w628217.w528274 (w482450 X) ((1 : w702044 p) : OnePoint (w702044 p))
  rw [fib] at h n
  rwa [w206583, n] at h

theorem w272469 (hsum : w530770 (X.w110838 0).up (w912045.v004607 X 0 1 ((0 : w702044 p) : OnePoint (w702044 p))) +
      w530770 (X.w110838 0).w807418 (w912045.v004607 X 0 1 ∞) ≤ κ) : (w482450 X).v201174 ≤ κ := by
  have e := w697611 X
  have h0 := w904492.w628217.w863831 (w482450 X) ((0 : w702044 p) : OnePoint (w702044 p)) (X.w110838 0).up
  have hinf := w904492.w628217.w863831 (w482450 X) ∞ (X.w110838 0).w807418
  rw [w406790] at h0 hinf
  linarith [w958634 X]

theorem w043951 (hgen : ∃ a b : w702044 p, a ≠ b ∧ a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧
      κ ≤ w225675 (w482450 X) ^ 2 - w530770 (w912045.v004607 X 0 1 (a : w702044 p))
          (w912045.v004607 X 0 1 (b : w702044 p))) :
    κ ≤ (w482450 X).v201174 := by
  obtain ⟨a, b, hab, ha0, w350689, w055743, hb1, hk⟩ := hgen
  have fin : (w482450 X).w106031 :=
    (w518792 p (w592841 p) (w741632 (X.w110838 0).up (w912045.w389865 X 0 1 1) (X.w110838 0).w807418)).fin
  rw [← w406790, ← w406790] at hk
  have w482155 := w145365 p (a := ((a : w702044 p) : OnePoint (w702044 p))) (b := ((b : w702044 p) : OnePoint (w702044 p)))
    (by simpa using hab) ((w482450 X).v892529 (a : w702044 p)) ((w482450 X).v892529 (b : w702044 p)) fin
  have w032096 := w081006 X a ha0 w350689
  have w246440 := w081006 X b w055743 hb1
  have box := w904492.w628217.w935685 (w482450 X) ((a : w702044 p) : OnePoint (w702044 p)) 0
    ((w482450 X).v892529 (a : w702044 p) ⊞₂ (w482450 X).v892529 (b : w702044 p))
  rw [w904492.w628217.w831344, zero_add, w661912 0, w360789] at box
  have w845694 := w904492.w628217.w863831 (w482450 X) ((a : w702044 p) : OnePoint (w702044 p))
    ((w482450 X).v892529 (a : w702044 p) ⊞₂ (w482450 X).v892529 (b : w702044 p))
  have self := w539883.w319931 ((w482450 X).v892529 (a : w702044 p)) ((w482450 X).v892529 (b : w702044 p))
  have w733626 : w225675 ((w482450 X).v892529 (a : w702044 p)) = w225675 (w482450 X) := w904492.w628217.w528274 _ _
  have c1 := w044525 (w482450 X) (w904492.w628217.w220534 (w904492.w143928.v254319 (w702044 p) p)
    ((w482450 X).v892529 (a : w702044 p) ⊞₂ (w482450 X).v892529 (b : w702044 p)))
  have c2 := w044525 ((w482450 X).v892529 (a : w702044 p) ⊞₂ (w482450 X).v892529 (b : w702044 p))
      ((w482450 X).v892529 (a : w702044 p))
  have w547014 : w225675 ((w482450 X).v892529 (a : w702044 p)) ^ 2 = w225675 (w482450 X) ^ 2 := by rw [w733626]
  linarith

theorem w551845 (hsum : w530770 (X.w110838 0).up (w912045.v004607 X 0 1 ((0 : w702044 p) : OnePoint (w702044 p))) +
      w530770 (X.w110838 0).w807418 (w912045.v004607 X 0 1 ∞) ≤ κ) (w375690 : κ ≤ (w482450 X).v201174) :
    w225675 (w482450 X) ^ 2 ≤
      (w482450 X).v748064 ((1 : w702044 p) : OnePoint (w702044 p))
          ((w482450 X).v892529 ((1 : w702044 p) : OnePoint (w702044 p))) := by
  have e := w697611 X
  have h0 := w904492.w628217.w863831 (w482450 X) ((0 : w702044 p) : OnePoint (w702044 p)) (X.w110838 0).up
  have hinf := w904492.w628217.w863831 (w482450 X) ∞ (X.w110838 0).w807418
  rw [w406790] at h0 hinf
  rw [w406790, w912045.w684561 X zero_ne_one]
  linarith

open Classical in
private def v388146 : GL (Fin 2) (w702044 p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1]
    (by simp)

open Classical in
private theorem w568067 (t : w702044 p) : (v388146 : GL (Fin 2) (w702044 p)) • ((t : w702044 p) : OnePoint (w702044 p)) =
    ((1 - t : w702044 p) : OnePoint (w702044 p)) := by
  simp [v388146, OnePoint.smul_some_eq_ite, neg_add_eq_sub]

open Classical in
private theorem w287769 : (v388146 : GL (Fin 2) (w702044 p)) • (∞ : OnePoint (w702044 p)) = ∞ := by
  simp [v388146, OnePoint.smul_infty_eq_ite]

open Classical in
private theorem w194749
    (hinf : X.a (w912045.w691818 p m 0 1) • w912045.v004607 X 0 1 ∞ = w912045.v004607 X 0 1 ∞) :
    (w482450 X).w091073 v388146 =
      (w482450 X).hom (X.act.hom (w912045.w691818 p m 0 1))
          (X.act.w553964 (w912045.w691818 p m 0 1) Unit) := by
  refine w904492.w628217.w028829 _ _ fun s => ?_
  induction s using OnePoint.rec with
  | infty => rw [w904492.w628217.w154097, w287769, w904492.w628217.w884748, w406790]; exact hinf.symm
  | coe t =>
    rw [w904492.w628217.w154097, w568067, w904492.w628217.w884748, w406790, w406790]
    exact (w912045.w882877 X zero_ne_one t).symm

open Classical in
private theorem w952274
    (hinf : X.a (w912045.w691818 p m 0 1) • w912045.v004607 X 0 1 ∞ = w912045.v004607 X 0 1 ∞) :
    (w482450 X).v748064 ((0 : w702044 p) : OnePoint (w702044 p)) ((w482450 X).v892529 ((0 : w702044 p) : OnePoint (w702044 p))) =
      (w482450 X).v748064 ((1 : w702044 p) : OnePoint (w702044 p))
          ((w482450 X).v892529 ((1 : w702044 p) : OnePoint (w702044 p))) := by
  have e := w194749 X hinf
  have w085608 : (v388146 (p := p)) • ((0 : w702044 p) : OnePoint (w702044 p)) = ((1 : w702044 p) : OnePoint (w702044 p)) := by
    rw [w568067, sub_zero]
  have ms := (w904492.w628217.w870212 (w482450 X) (w482450 X) ((0 : w702044 p) : OnePoint (w702044 p))
    ((w482450 X).v892529 ((1 : w702044 p) : OnePoint (w702044 p))) (v388146 (p := p))).2.2
  have fib : (w482450 X).v892529 ((1 : w702044 p) : OnePoint (w702044 p)) =
      w322504.w842033 (X.act.hom (w912045.w691818 p m 0 1)) (X.act.w553964 (w912045.w691818 p m 0 1) Unit)
        ((w482450 X).v892529 ((0 : w702044 p) : OnePoint (w702044 p))) := by
    rw [← w904492.w628217.w884748, ← e, w904492.w628217.w154097, w085608]
  rw [w085608, e] at ms
  have key : w904492.w628217.v748064 ((0 : w702044 p) : OnePoint (w702044 p))
      (w322504.w842033 (X.act.hom (w912045.w691818 p m 0 1)) (X.act.w553964 (w912045.w691818 p m 0 1) Unit)
        ((w482450 X).v892529 ((0 : w702044 p) : OnePoint (w702044 p))))
      ((w482450 X).hom (X.act.hom (w912045.w691818 p m 0 1))
          (X.act.w553964 (w912045.w691818 p m 0 1) Unit)) =
      (w482450 X).v748064 ((0 : w702044 p) : OnePoint (w702044 p)) ((w482450 X).v892529 ((0 : w702044 p) : OnePoint (w702044 p))) :=
    w904492.w628217.w199524 _ _ _ _ _
  rw [← fib] at key
  exact key.symm.trans ms

omit [Fact p.Prime] in
private theorem w233278 : v657442 (v663444 1 : w617383 p m) ⊓ v657442 ((p : ZMod (p ^ (m + 1))) • v663444 0) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩ := And.intro
      (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).1)
    (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).2)
  have h1 := congrArg (fun v : w617383 p m => v 1) hd
  simp at h1
  simp [← h1]

omit [Fact p.Prime] in
private theorem w408441 : v657442 (v663444 1 : w617383 p m) ⊓ v657442
    ((p : ZMod (p ^ (m + 1))) • (v663444 0 + v663444 1)) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩ := And.intro
      (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).1)
    (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).2)
  have h0 := congrArg (fun v : w617383 p m => v 0) hd
  simp at h0
  rw [← hd, smul_smul, h0, zero_smul]

omit [Fact p.Prime] in
private theorem w274744 : v657442 (v663444 1 : w617383 p m) ⊔ v657442 ((p : ZMod (p ^ (m + 1))) • (v663444 0 + v663444 1)) =
    v657442 (v663444 1 : w617383 p m) ⊔ v657442 ((p : ZMod (p ^ (m + 1))) • v663444 0) := by
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;>
    refine (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_sup.2 ?_)
  · exact ⟨(p : ZMod (p ^ (m + 1))) • v663444 1,
        Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      (p : ZMod (p ^ (m + 1))) • v663444 0, Submodule.mem_span_singleton_self _, by
        rw [smul_add, add_comm]⟩
  · exact ⟨-((p : ZMod (p ^ (m + 1))) • v663444 1), Submodule.neg_mem _ (Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self _)), (p : ZMod (p ^ (m + 1))) • (v663444 0 + v663444 1),
      Submodule.mem_span_singleton_self _, by rw [smul_add]; abel⟩

theorem w767689
    (hinf : w912045.v004607 X 0 1 ∞ = X.ζ (v657442 (v663444 1)) ⊞₂ X.ζ
        (v657442 ((p : ZMod (p ^ (m + 1))) • v663444 0))) :
    X.a (w912045.w691818 p m 0 1) • w912045.v004607 X 0 1 ∞ = w912045.v004607 X 0 1 ∞ := by
  have fg := fun v : w617383 p m => (Or.inl (Submodule.fg_span_singleton v) : w480725 (v657442 v))
  rw [hinf, w033884.w658576, X.w217645 _ (fg _), X.w217645 _ (fg _), w650187, w650187, map_smul,
    w912045.w346525 zero_ne_one, w912045.w051470 zero_ne_one]
  have neg : v657442 (-v663444 1 : w617383 p m) = v657442 (v663444 1) := by
    rw [← neg_one_smul (ZMod (p ^ (m + 1))) (v663444 1 : w617383 p m)]
    exact Submodule.span_singleton_smul_eq isUnit_one.neg _
  rw [neg, X.w727006.mod _ _ (fg _) (fg _), X.w727006.mod _ _ (fg _) (fg _), w233278, w408441,
      w274744]

theorem w542394
    (hinf : w912045.v004607 X 0 1 ∞ = X.ζ (v657442 (v663444 1)) ⊞₂ X.ζ (v657442 ((p : ZMod (p ^ (m + 1))) • v663444 0)))
    (hsum : w530770 (X.w110838 0).up (w912045.v004607 X 0 1 ((0 : w702044 p) : OnePoint (w702044 p))) +
      w530770 (X.w110838 0).w807418 (w912045.v004607 X 0 1 ∞) ≤ κ)
    (hgen : ∃ a b : w702044 p, a ≠ b ∧ a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧
      κ ≤ w225675 (w482450 X) ^ 2 - w530770 (w912045.v004607 X 0 1 (a : w702044 p))
          (w912045.v004607 X 0 1 (b : w702044 p))) :
    (w482450 X).w106031 ∧ (w482450 X).v201174 ≤ κ ∧
      ∀ t : w702044 p, w225675 (w482450 X) ^ 2 ≤ (w482450 X).v748064 (t : w702044 p) ((w482450 X).v892529 (t : w702044 p)) := by
  have w375690 := w043951 X hgen
  refine ⟨(w518792 p (w592841 p) (w741632 (X.w110838 0).up (w912045.w389865 X 0 1 1) (X.w110838 0).w807418)).fin,
    w272469 X hsum, fun t => ?_⟩
  by_cases h0 : t = 0
  · subst h0
    rw [w952274 X (w767689 X hinf)]
    exact w551845 X hsum w375690
  by_cases h1 : t = 1
  · subst h1
    exact w551845 X hsum w375690
  exact w081006 X t h0 h1

end Omega
end w439130.w906888.w565755.w569116.w235018

end

end
