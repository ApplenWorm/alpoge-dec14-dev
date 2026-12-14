import P.M56452
import P.M84421

set_option autoImplicit false
noncomputable section
namespace w581521.w243304.w164232
open Matrix w581521.w397618 w581521.w397618.w534253 w581521.v169275
open w933418 (v921748 w940399 Eqv w932892 w277309 v083616 v159054 v836415)
open w234091 (w014140 w608540 w125699 w917721 w587449 w825642 w964141 v674970)
open w380013.K (w912113)
variable {D : w063846} {n M N Q R p j : ℕ} {γ β : w473129 D.n} {v : v921748 p} {V : ValuationSubring ℂ} {U U' : w427199 D.n ℤ}

def w290879 (N : ℕ) (U : w427199 D.n ℤ) : Prop := ∀ z : w427199 D.n ℤ, (∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) → w217210 N (U * z) (z * U)
theorem w879270 {z : w427199 D.n ℂ} (a : ∀ i j, IsAlgebraic ℚ (z i j)) (c : w240050.w620167.w823596 D z) :
    w274932 fun _ V => ∀ N (U : w427199 D.n ℤ), w290879 N U → ∀ i j, (w626589 (w210557 U) * z - z * w626589 (w210557 U) : w427199 D.n ℂ) i j ∈ w385141 V N := by
  let W := Submodule.span ℚ (Set.range fun q : _ × _ => z q.1 q.2)
  have : FiniteDimensional ℚ W := .span_of_finite ℚ (Set.finite_range _)
  let b := Module.finBasis ℚ W
  choose φ hφ using fun k => LinearMap.exists_extend (b.coord k)
  choose d w _ d0 hw _ using fun k => w234091.w106430 (z.map (φ k)) (z.map (φ k))
  have d1 : ∀ k, (d k : ℂ) ≠ 0 := fun k => Nat.cast_ne_zero.2 (d0 k).ne'
  have e : z = ∑ k, ((b k).1 / d k) • w626589 (w210557 (w k)) := Matrix.ext fun i j => by
    have := congrArg Subtype.val (b.sum_repr ⟨z i j, Submodule.subset_span ⟨(i, j), rfl⟩⟩)
    rw [Submodule.coe_sum] at this
    rw [Matrix.sum_apply]
    refine this.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [show w210557 (w k) = _ from hw k, ← b.coord_apply, ← show φ k (z i j) = _ from LinearMap.congr_fun (hφ k) ⟨z i j, _⟩]
    simp [Rat.smul_def]; field_simp [d1 k]
  have w364621 : ∀ k x, w k * ad D.L ℤ x = ad D.L ℤ x * w k := fun k x => w380013.K.w096662 (show w210557 _ = w210557 _ by
    have := c (Int.cast ∘ x)
    rw [show ad D.L ℂ (Int.cast ∘ x) = (ad D.L ℤ x).map Int.cast from Matrix.ext fun i j => by simp [ad, Matrix.sum_apply, -zsmul_eq_mul]] at this
    rw [map_mul, map_mul, show w210557 (w k) = _ from hw k, smul_mul_assoc, mul_smul_comm]
    refine congrArg _ (Matrix.ext fun i j => ?_)
    have := congrArg (fun A => φ k (A i j)) this
    simp only [mul_apply, map_apply, mul_comm (z _ _), ← zsmul_eq_mul, map_sum, map_zsmul] at this
    simpa [mul_apply, mul_comm] using this.symm)
  refine w770691 (w858985 fun k => w152416 (c := (b k).1 / d k) (mem_algebraicClosure_iff.1 (div_mem ((Submodule.span_le
    (p := w340002.toSubalgebra.toSubmodule)).2 (by rintro _ ⟨q, rfl⟩; exact mem_algebraicClosure_iff.2 (a _ _)) (b k).2)
      (natCast_mem _ _)))) fun p V _ _ h N U k i j => ?_
  rw [e, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Matrix.sum_apply]
  refine sum_mem fun t _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  exact w837436 (h t) (w244208 (k _ (w364621 t)) i j)
def w145145 (V : ValuationSubring ℂ) (N : ℕ) (U : w427199 D.n ℤ) : Prop := ∀ x, (∀ i, x i ∈ V) → w176945 D x → ∃ x', (∀ i, x' i ∈ V) ∧ w176945 D x' ∧
  ∀ i, (w626589 (w210557 U) *ᵥ x - x') i ∈ w385141 V N
theorem v888293 (f670928 : w240050.w612598) (D : w063846) : w274932 fun _ V => ∀ N (U : w427199 D.n ℤ), w290879 N U → w145145 V N U := by
  obtain ⟨e, w140793, al, -⟩ := f670928 D
  have ce := (w240050.w620167.v276023 w140793).map Complex.ofRealHom
  replace al : ∀ i j, IsAlgebraic ℚ (e.map Complex.ofRealHom i j) := fun i j => (al i j).algebraMap
  refine w770691 (w283471 (w879270 al ce) (w858985 fun q : _ × _ => w152416 (al q.1 q.2))) fun p V _ _ ⟨a, b⟩ N U c x w790841 w484959 => ?_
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
theorem w534934 (c : w145145 v.V (p ^ j) U) (A : w427199 D.n ℤ) (h : w932892 v D j (w210557 γ.1) 1) : w932892 v D j (w210557 (A * γ.1 * U)) (w210557 (A * U)) :=
  w741378.2 fun x w790841 w484959 => by
    obtain ⟨x', a, b, e⟩ := c x w790841 w484959
    have := w101927 (w449319 A) fun i => add_mem (sub_mem (w101927 (w449319 γ.1) e i) (e i)) (w257794.1 h x' a b i)
    convert this using 3
    simp only [map_mul, ← mulVec_mulVec, ← mulVec_sub]
    congr 1; ext i; simp only [mulVec_sub, Pi.sub_apply]; ring
theorem w088027 {α β δ : w427199 D.n ℚ} (a : w932892 v D j α β) (b : w932892 v D j β δ) : w932892 v D j α δ := w741378.2 fun x m c i => by
  simpa using add_mem (w741378.1 a x m c i) (w741378.1 b x m c i)
abbrev w283547 (N : ℕ) : w427199 n ℤ →+* w427199 n (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix
theorem w172346 {A B : w427199 n ℤ} : w217210 N A B ↔ w283547 N A = w283547 N B := w014140
theorem w003214 {A B U U' : w427199 n ℤ} (i : w217210 N (U * U') 1) (c : w217210 N (U * A) (B * U)) : w217210 N B (U * A * U') := by
  rw [w172346] at *
  rw [map_mul, c, ← map_mul, mul_assoc, map_mul, i, map_one, mul_one]
theorem w876765 {A B U U' : w427199 n ℤ} (i : w217210 N (U * U') 1) (i' : w217210 N (U' * U) 1) (c : w217210 N (U * A) (B * U)) : w217210 N (U' * B) (A * U') := by
  have := w003214 i c
  rw [w172346] at *
  rw [map_mul, this, ← map_mul, mul_assoc, ← mul_assoc U', map_mul, i', map_one, one_mul]
theorem w894007 {A B U U' : w427199 n ℤ} (i : w217210 N (U * U') 1) (c : w217210 N (U * A) (B * U)) (a : w217210 N A 1) : w217210 N B 1 :=
  w917721 (w003214 i c) (w917721 (by simpa using w587449 (w587449 (w608540 (A := U)) a) (w608540 (A := U'))) i)
theorem w803364 (d : N * p ^ j ∣ R) (i : w217210 R (U * U') 1) (c : w217210 R (U * γ.1) (β.1 * U)) (k : w145145 v.V (p ^ j) U') (b : β ∈ D.w499190 M)
    (a : γ ∈ v836415 v D N j) : β ∈ v836415 v D N j :=
  have d₁ := (Dvd.intro _ rfl).trans d; have d₂ := (Dvd.intro_left _ rfl).trans d
  ⟨w784756 b (w894007 (w825642 d₁ i) (w825642 d₁ c) (w751940 a.1)),
    w088027 (w061472 (w825642 d₂ (w003214 i c))) (w088027 (w534934 k U a.2) (map_one w210557 ▸ w061472 (w825642 d₂ i)))⟩

variable {T : w534253} {o : w057085 T D} {m : T.w558391} {C : D.v410370} {g g' : T.G} {A : Subgroup T.G} {f : T.R} {σ : ℂ ≃+* ℂ} {y y' : w295602 D.n ℝ}
  {u : ℕ → w427199 D.n ℤ} {Ψ : T.R ≃+* T.R}
theorem w042588 (k : C.w180751 σ y y' u) (w669257 : 0 < R) (w654583 : 3 ∣ M) (d : M ∣ R) (h : γ ∈ D.w499190 M) :
    ∃ β ∈ D.w499190 M, w217210 R (u R * γ.1) (β.1 * u R) := by
  obtain ⟨⟨u', wf, -⟩, w, l, -⟩ := v674970 D (w964141 C) σ y y' u k
  obtain ⟨z, v, n, c⟩ := (w964141 C).tot R σ y y' u w669257 (w654583.trans d) k _ (C.wf _ _ _ _ (l γ (w912113 w654583 h)).2).1
  obtain ⟨β, b, -, e⟩ := w γ (w912113 w654583 h) z v n
  have := w917721 (w587449 (w125699 c) w608540) (e R w669257)
  exact ⟨β, w784756 b (w894007 (w825642 d (wf.inv R w669257).2) (w825642 d this) (w751940 h)), this⟩
theorem v233583 (w113447 : w681509) (is : Is o 1 C M m) (M0 : 0 < M) (w654583 : 3 ∣ M) (k : C.w180751 σ y y' u) (a : w696799 C o m M σ u Ψ) (q : 0 < Q)
    (hA : ∀ g, ∀ γ ∈ D.w499190 Q, o.mat g = w277309 γ.1 → g ∈ A) (le : A ≤ m.Γ) (hγ : γ ∈ D.w499190 M) (hβ : β ∈ D.w499190 M) (e : o.mat g = w858857 γ)
    (e' : o.mat g' = w858857 β) (c : w217210 (M * Q) (u (M * Q) * γ.1) (β.1 * u (M * Q))) (r : f ∈ T.v062926 A) (r' : T.ρ g f ∈ T.v062926 A) :
    Ψ (T.ρ g f) = T.ρ g' (Ψ f) := by
  have mv := a.2.2 Q A q hA
  have w410163 : ∀ (t : ℂˣ) x i, T.ev (t • x) (m.z i) = t * T.ev x (m.z i) := fun t x i => (m.w617143 i t x).trans (by rw [pow_one])
  have w476996 : ∀ {x x'}, T.w737117 σ Ψ A x x' → ∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i)) := fun q i => by
    rw [← q _ fun g a => w053239 m i g (le a), a.2.1]
  have w450000 : ∀ x x' w, C.w180751 σ (o.pr x) (o.pr x') w → w217210 (M * Q) (w (M * Q)) (u (M * Q)) →
      (∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i))) → T.w737117 σ Ψ A x x' := fun x x' w a b e => by
    obtain ⟨s, q⟩ := mv x x' w a b
    obtain ⟨I, n, -⟩ := m.w729444 x'
    obtain rfl : s = 1 := Units.ext ((mul_eq_right₀ (left_ne_zero_of_mul (map_mul (T.ev x') _ _ ▸ n))).1
      ((w410163 s x' _).symm.trans ((w476996 q _).trans (e _).symm)))
    rwa [one_smul] at q
  have eg : ∀ g ∈ m.Γ, ∀ x i, T.ev (g • x) (m.z i) = T.ev x (m.z i) := fun g a x i => by rw [← T.w231077 g (m.z i) x, w053239 m i g a]
  refine sub_eq_zero.1 ((w113447 T).1 _ fun x' => ?_)
  obtain ⟨x', rfl⟩ := MulAction.surjective g' x'
  obtain ⟨_, w, n, b⟩ := w234091.v747052.w640732 v674970 (T := w964141 C) k (Nat.mul_pos M0 q) (w654583.mul_right _) _ (o.im.1.le ⟨x', rfl⟩)
  obtain ⟨x, rfl⟩ := o.im.1.ge (C.wf _ _ _ _ n).1
  obtain ⟨s, q⟩ := mv x x' w n b
  have w617143 : ∀ i, T.ev x' (m.z i) = σ (T.ev (Units.map σ.symm.toMonoidHom s⁻¹ • x) (m.z i)) := fun i => by simp [w410163, ← w476996 q i]
  rw [(o.im.2 x _).2 ⟨Units.map σ.symm.toMonoidHom s⁻¹, rfl⟩] at n
  generalize Units.map σ.symm.toMonoidHom s⁻¹ • x = x at n w617143
  rw [map_sub, T.w231077, w450000 _ _ w n b w617143 f r, w450000 (g • x) _ _ (by
    rw [w152863 e, w152863 e']; exact w530497 ((v674970 _ (w964141 C) _ _ _ _ n).2.2.1 γ (w912113 w654583 hγ)).2 (w912113 w654583 hβ)) (by
      rw [w172346] at b c ⊢
      rw [map_mul, map_mul, b, ← mul_assoc, ← map_mul, ← c, ← map_mul, mul_assoc, γ.mul_inv, mul_one]) (fun i => by
    rw [eg _ ((w868153 is).2 ⟨_, hγ, e⟩), eg _ ((w868153 is).2 ⟨_, hβ, e'⟩), w617143]) _ r', T.w231077, sub_self]

theorem w977499 (f670928 : w240050.w612598) (w317680 : w234091.w001289) (w113447 : w681509) (w553964 : w256755) : w692771 := fun D C M T o m M0 w654583 is => by
  refine w770691 (w283471 (v888293 f670928 D) (w553964 D C M T o m M0 w654583 is).2.1) fun p V hp _ ⟨cm, w553964⟩ lt σ y y' u Ψ N j A k _ a cN l => ?_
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
