import P.M97992
import P.M30974

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w243304.w164232
open Matrix w581521.w397618 w581521.w397618.w534253 w581521.v169275
open w933418 (v921748 w940399 Eqv w932892 w277309 v083616 v159054 v836415)
open w234091 (w014140 w608540 w125699 w917721 w587449 w825642 w964141 v674970)
open w380013.K (w912113)
variable {D : w063846} {n M N Q R p j : ℕ} {γ β : w473129 D.n} {v : v921748 p} {V : ValuationSubring ℂ} {U U' : w427199 D.n ℤ}
theorem w404769 {b k : ℕ} {z : w427199 D.n ℂ} {a : Fin k → ℂ} {Y : Fin k → w427199 D.n ℤ} (ha : ∀ i, w399838.w123946 b (a i))
    (hY : ∀ i x, Y i * ad D.L ℤ x = ad D.L ℤ x * Y i) (he : z = ∑ i, a i • v083616 (w277309 (Y i))) :
    w399838.Ab b fun _ V => ∀ N (U : w427199 D.n ℤ), w290879 N U → ∀ i j, (w626589 (w210557 U) * z - z * w626589 (w210557 U) : w427199 D.n ℂ) i j ∈ w385141 V N := by
  replace he : z = ∑ t, a t • w626589 (w210557 (Y t)) := he
  refine w399838.M.w770691 (w399838.M.w858985 fun t => w399838.M.w152416 (ha t)) fun p V _ _ h N U c i j => ?_
  rw [he, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Matrix.sum_apply]
  refine sum_mem fun t _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  exact w837436 (h t) (w244208 (c _ (hY t)) i j)
theorem w152700 {ℱ : ℕ → ℕ} (f670928 : w240050.w612598) (en : w399838.M.w612598 ℱ) {R : ℕ} (s₀ : w399838.w224615 D R) :
    w399838.Ab (ℱ R) fun _ V => ∀ N (U : w427199 D.n ℤ), w290879 N U → w145145 V N U := by
  obtain ⟨e, w140793, -, -⟩ := f670928 D
  have ce := (w240050.w620167.v276023 w140793).map Complex.ofRealHom
  obtain ⟨al, k₀, a₀, Y₀, ha₀, w896554, he₀⟩ := en D R e s₀ w140793
  replace he₀ : e.map Complex.ofRealHom = ∑ i, a₀ i • v083616 (w277309 (Y₀ i)) := he₀
  refine w399838.M.w770691 (w399838.M.w283471 (w404769 ha₀ w896554 he₀) (w399838.M.w858985 fun q : _ × _ => w399838.M.w152416 (c := e.map Complex.ofRealHom q.1 q.2) (al q.1 q.2)))
    fun p V _ _ ⟨a, b⟩ N U c x w790841 w484959 => ?_
  have z : e.map Complex.ofRealHom *ᵥ x = 0 := L.w128633 D.mem (by
    rw [ce.ad, ← ce]
    refine Matrix.ext fun i k => congrFun (f := ad D.L ℂ x *ᵥ v337716 (e.col k)) (g := 0) ?_ i
    rw [L.w605519, neg_eq_zero, ← mulVec_single_one]
    have := (w140793.2 (Pi.single k 1)).1
    generalize e *ᵥ Pi.single k 1 = t at this
    induction this using Submodule.span_induction with
    | mem y h => exact w484959 y h
    | zero => rw [show v337716 (0 : w295602 D.n ℝ) = 0 from funext fun _ => Complex.ofReal_zero, L.w611040, zero_mulVec]
    | add s t _ _ h h' => rw [show v337716 (s + t) = v337716 s + v337716 t from funext fun _ => Complex.ofReal_add _ _, L.w512220, add_mulVec, h, h', add_zero]
    | smul s t _ h => rw [show v337716 (s • t) = (s : ℂ) • v337716 t from funext fun _ => Complex.ofReal_mul _ _, L.w758509, smul_mulVec, h, smul_zero])
  have w093729 := w807672 (w449319 U) w790841
  refine ⟨w626589 (w210557 U) *ᵥ x - e.map Complex.ofRealHom *ᵥ w626589 (w210557 U) *ᵥ x, fun i => sub_mem (w093729 i) (w807672 (fun i k => b (i, k)) w093729 i),
    fun y h => ?_, fun i => ?_⟩
  · rw [mulVec_sub, mulVec_mulVec _ _ (e.map _), w063846.w046811, ce, ← ce.ad, show e.map Complex.ofRealHom *ᵥ v337716 y = v337716 y from
      (L.w801708 e y).symm.trans (congrArg v337716 (w140793.1 y h)), sub_self]
  · have := neg_mem (w269145 (a N U c) w790841 i)
    rwa [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, z, mulVec_zero, zero_sub, Pi.neg_apply, neg_neg, ← sub_sub_cancel (w626589 (w210557 U) *ᵥ x)
      (_ *ᵥ _)] at this
theorem w250031 {ℱ : ℕ → ℕ} {S : w911996} (w983202 : w399838.w265480 ℱ) (f670928 : w240050.w612598) (w317680 : w234091.w001289) (w113447 : w681509) (en : w399838.M.w612598 ℱ) (w553964 : w399838.M.w256755 ℱ S) : w399838.M.w692771 (w399838.w733626 ℱ) S := fun D C M T o m R z₀ => by
  obtain ⟨M0, w654583, is, _, _⟩ := z₀.w570199
  have := w983202.v157470 z₀.sd.1
  refine w399838.M.w770691 (w399838.M.w283471 (w152700 f670928 en z₀.sd) (w553964 D C M T o m R z₀).2.1) fun p V hp _ ⟨cm, w553964⟩ lt σ y y' u Ψ N j A k _ a cN l => ?_
  obtain ⟨A', l', w053395, -⟩ := w553964 lt N j cN
  obtain rfl : A = A' := Subgroup.ext fun g => (l g).trans (l' g).symm
  obtain ⟨u', wf, k', -⟩ := (v674970 D (w964141 C) σ y y' u k).1
  have w314287 := Nat.mul_pos (Nat.pos_of_ne_zero fun z : N = 0 => hp.ne_one (by simpa [z] using cN)) (pow_pos hp.pos j)
  have w828684 : 0 < M * N * p ^ j := mul_assoc M N _ ▸ Nat.mul_pos M0 w314287
  have w669257 := Nat.mul_pos M0 w828684
  have w144888 : ∀ {σ y y' u} R, C.w180751 σ y y' u → 0 < R → p ^ j ∣ R → w145145 V (p ^ j) (u R) := fun R k r d =>
    cm _ _ fun z c => w825642 d (w317680 D C _ _ _ _ k z c R r)
  have w983981 := fun {γ β g g' f} => v233583 (γ := γ) (β := β) (g := g) (g' := g') (f := f) w113447 is M0 w654583 k a w828684
    (fun g γ h e => (l g).2 ⟨γ, w668241 h, e⟩) w053395.2.1
  have fx : ∀ f, Ψ f ∈ T.v062926 A ↔ f ∈ T.v062926 A := fun f => ⟨fun r g h => ?_, fun r g' h => ?_⟩
  · refine ⟨fx, fun g hg g' hg' h => ?_⟩
    obtain ⟨γ, hγ, e⟩ := (w868153 is).1 hg
    obtain ⟨γ', hγ', e'⟩ := (w868153 is).1 hg'
    obtain ⟨β, hβ, c⟩ := w042588 k w669257 w654583 (Dvd.intro _ rfl) hγ
    obtain ⟨b, w779527⟩ := w452437 o hβ
    have w774495 := mul_mem (inv_mem hg') ((w868153 is).2 ⟨β, hβ, w779527⟩)
    obtain ⟨s, w975141, w⟩ := v709014 (g := g'⁻¹ * b) w053395.1 w053395.2.1 (fun f r => by
      obtain ⟨f, rfl⟩ := Ψ.surjective f
      replace r := (fx f).1 r
      rw [w735624, ← w983981 hγ hβ e w779527 c r fun s a => by
        rw [← w735624, show s * g = g * (g⁻¹ * s * g) by group, w735624, r (g⁻¹ * s * g) (w053395.2.2.conj_mem' ⟨s, w053395.2.1 a⟩ a ⟨g, hg⟩)],
        h f r, ← w735624, inv_mul_cancel, map_one]; rfl) (o.sec y)
    obtain rfl := inv_mul_eq_one.1 (m.free _ (mul_mem (inv_mem (w053395.2.1 w975141)) w774495) (o.sec y) 1 (by rw [mul_smul, w, inv_smul_smul, one_smul]))
    obtain ⟨t, rfl⟩ : ∃ t, β = γ' * t := ⟨γ'⁻¹ * β, by group⟩
    replace w975141 := (w454632 (γ := t) l (by rw [map_mul, w779527, w468747, e', ← w468747, ← map_mul, inv_mul_cancel_left])).1 w975141
    have d : N * p ^ j ∣ M * (M * N * p ^ j) := ⟨M * M, by ring⟩
    have co := (wf.w555095 _ _ w669257 d).1
    replace c := w917721 (w587449 co w608540) (w917721 (w825642 d c) (w587449 w608540 (w125699 co)))
    rw [e, e', show w277309 _ * w858857 γ = w210557 _ from (map_mul w210557 _ _).symm, show w858857 γ' * w277309 _ = w210557 _ from (map_mul w210557 _ _).symm]
    refine ⟨?_, w088027 (w061472 (w825642 (Dvd.intro_left _ rfl) c)) (w534934 (w144888 _ k w314287 (Dvd.intro_left _ rfl)) γ'.1 w975141.2)⟩
    choose Z w512847 using w917721 (w825642 (Dvd.intro _ rfl) c) (w587449 (w587449 (w608540 (A := γ'.1))
      (w825642 (Dvd.intro_left _ rfl) (w751940 w975141.1))) w608540)
    exact ⟨0, of Z, Matrix.ext fun s t => by simpa using congrArg (Int.cast : ℤ → ℚ) (w512847 s t)⟩
  · obtain ⟨γ, hγ, e⟩ := (l g).1 h
    obtain ⟨A₁, o₁, f₁⟩ := T.w955998 f
    obtain ⟨A₂, o₂, f₂⟩ := T.w955998 (T.ρ g f)
    obtain ⟨Q, q, hQ⟩ := (o.op _).1 ((T.up _ m.op.1).2.1 _ ((T.up _ o₁).2.1 _ o₂))
    have q' := Nat.mul_pos q w828684
    have d : M * N * p ^ j ∣ M * (Q * (M * N * p ^ j)) := ⟨M * Q, by ring⟩
    have hM := w912113 (Dvd.intro _ rfl) hγ.1
    obtain ⟨β, hβ, c⟩ := w042588 k (Nat.mul_pos M0 q') w654583 (Dvd.intro _ rfl) hM
    obtain ⟨b, w779527⟩ := w452437 o hβ
    exact Ψ.injective ((v233583 w113447 is M0 w654583 k a q' (fun g γ h => hQ g γ (w912113 (Dvd.intro _ rfl) h)) inf_le_left hM hβ e w779527 c
      (fun g a => f₁ g a.2.1) fun g a => f₂ g a.2.2).trans (r b ((l b).2 ⟨β, w803364 d (wf.inv _ (Nat.mul_pos M0 q')).2 c
        (w144888 _ k' (Nat.mul_pos M0 q') ((Dvd.intro_left _ rfl).trans d)) hβ hγ, w779527⟩)))
  · obtain ⟨β, hβ, e⟩ := (l g').1 h
    have hM := w912113 (Dvd.intro _ rfl) hβ.1
    obtain ⟨γ, hγ, c⟩ := w042588 k' w669257 w654583 (Dvd.intro _ rfl) hM
    obtain ⟨g, eg⟩ := w452437 o hγ
    have := r g ((l g).2 ⟨γ, w803364 (Dvd.intro_left _ rfl) (wf.inv _ w669257).1 c (w144888 _ k w669257 ⟨M * (M * N), by ring⟩) hγ hβ, eg⟩)
    rw [← w983981 hγ hM eg e (w876765 (wf.inv _ w669257).1 (wf.inv _ w669257).2 c) r (this.symm ▸ r), this]
end w581521.w243304.w164232
