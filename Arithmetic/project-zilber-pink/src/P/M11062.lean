import P.M33291
import P.M48485
import P.M42012
import P.M12206
import P.M95820

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w701186
open w581521.w234091 hiding k
open Matrix w581521.L w581521.w234091.v747052 w581521.w397618 w581521.w397618.w534253
open w581521.w933418 (w940399 v159054 w015331)
open w581521.w234091.w566471 (w772619)
variable {D D' E : w063846} {α : w892880 D'.n D.n ℚ} {β : w892880 D.n D'.n ℚ} {d M N Q p : ℕ} {y y' : w295602 D.n ℝ} {γ : w473129 D.n}

theorem w354353 (β : w892880 E.n D'.n ℚ) (α : w892880 D'.n D.n ℚ) (y : w295602 D.n ℝ) : v159054 (β * α) y = v159054 β (v159054 α y) :=
  (congrArg (· *ᵥ y) (w932100 β α)).trans (mulVec_mulVec _ _ _).symm
theorem w221738 (y : w295602 D.n ℝ) : v159054 (D' := D) 1 y = y := (congrArg (· *ᵥ y) w261683).trans (one_mulVec y)
theorem w149260 (γ : w473129 D.n) (y : w295602 D.n ℝ) : v159054 (D' := D) (w277309 γ.1) y = v089970 γ y := congrFun (v286093.w555126 γ) y
theorem w110854 {β : w892880 E.n D'.n ℚ} (h : D.Hom D' α) (h' : D'.Hom E β) : D.Hom E (β * α) :=
  ⟨w120012 h.1 h'.1, fun y m => (w354353 β α y).symm.subst (motive := (· ∈ E.X)) (h'.2 _ (h.2 y m))⟩
theorem w773418 {m n : ℕ} {A : w892880 m n ℚ} : (∀ i j, (d * A i j).den = 1) ↔ ∃ B, w277309 B = (d : ℚ) • A :=
  ⟨fun h => ⟨of fun i j => (d * A i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h i j)⟩,
    fun ⟨B, e⟩ i j => by rw [show d * A i j = B i j from (congrFun₂ e i j).symm, Rat.den_intCast]⟩
theorem v745907 {x : ℚ} (h : (d * x).den = 1) (c : d ∣ N) : (N * x).den = 1 := by
  obtain ⟨c, rfl⟩ := c
  rw [Nat.cast_mul, mul_right_comm, ← Rat.coe_int_num_of_den_eq_one h, ← Int.cast_natCast c, ← Int.cast_mul, Rat.den_intCast]
theorem w460047 (h : w940399 D D' d α) (p : 0 < N) (c : d ∣ N) : w940399 D D' N α :=
  ⟨p, h.2.1, h.2.2.imp fun _ ⟨a, b, e, f⟩ => ⟨a, b, e, fun i j => ⟨v745907 (f i j).1 c, v745907 (f i j).2 c⟩⟩⟩
theorem w169814 (h : D.Hom D' α) (h' : D'.Hom D β) (a : β * α = 1) (b : α * β = 1) : ∃ d, w940399 D D' d α :=
  let ⟨d, A, B, p, e, e'⟩ := w106430 α βᵀ
  ⟨d, p, h, β, h', a, b, fun i j => ⟨w773418.2 ⟨A, e⟩ i j, w773418.2 ⟨B, e'⟩ i j⟩⟩
theorem w790773 (h : w940399 D D' d α) : ∃ β, w940399 D' D d β ∧ β * α = 1 ∧ α * β = 1 :=
  h.2.2.imp fun _ ⟨a, b, e, f⟩ => ⟨⟨h.1, a, α, h.2.1, e, b, fun i j => (f j i).symm⟩, b, e⟩
theorem w274327 (h : w940399 D D' d α) : ∃ A, w277309 A = (d : ℚ) • α := w773418.1 fun i j => (h.2.2.choose_spec.2.2.2 i j).1
theorem w138600 {β : w892880 E.n D'.n ℚ} (h : w940399 D D' d α) (h' : w940399 D' E N β) : ∃ d, w940399 D E d (β * α) :=
  let ⟨α', a, b, c⟩ := w790773 h; let ⟨β', a', b', c'⟩ := w790773 h'
  w169814 (w110854 h.2.1 h'.2.1) (w110854 a'.2.1 a.2.1) (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc β', b', Matrix.one_mul, b])
    (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc α, c, Matrix.one_mul, c'])
theorem w285445 (h : w940399 D D' d α) : D.v463352 D' α := by
  obtain ⟨β, -, a, b⟩ := w790773 h
  have e := rank_mul_le_right β α
  have e' := rank_mul_le_left α β
  rw [a, rank_one, Fintype.card_fin] at e
  rw [b, rank_one, Fintype.card_fin] at e'
  exact ⟨α.rank_le_width.antisymm e, (e.trans α.rank_le_height).antisymm (e'.trans α.rank_le_width), h.2.1⟩
theorem w535198 (h : D.v463352 D' α) : ∃ d, w940399 D D' d α := by
  obtain ⟨β, a, b⟩ := w786551 h.1 h.2.1
  refine w169814 h.2.2 ⟨w994220 h.2.2.1 a b, fun y m => ?_⟩ b a
  obtain ⟨x, k, rfl⟩ := (w984431 h).2 m
  exact ((w354353 β α x).symm.trans (by rw [b, w221738])).symm.subst (motive := (· ∈ D.X)) k
theorem w608345 {n : ℕ} (c : ℤ) (A : w427199 n ℤ) : w277309 (c • A) = (c : ℚ) • w277309 A := Matrix.ext fun _ _ => Int.cast_mul _ _
theorem w199386 {n : ℕ} (A B : w427199 n ℤ) : w277309 (A + B) = w277309 A + w277309 B := Matrix.ext fun _ _ => Int.cast_add _ _
theorem w069287 {n : ℕ} : w277309 (1 : w427199 n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem w627149 {A : w892880 D'.n D.n ℤ} {B : w892880 D.n D'.n ℤ} (a : w277309 A = (d : ℚ) • α) (b : w277309 B = (d : ℚ) • β) (e : α * β = 1) :
    A * B = ((d ^ 2 : ℕ) : ℤ) • (1 : w427199 D'.n ℤ) := w096662 (by
  rw [w418333, a, b, Matrix.smul_mul, Matrix.mul_smul, e, w608345, w069287, smul_smul, Int.cast_natCast, pow_two, Nat.cast_mul])
theorem w751940 (h : γ ∈ D.w499190 M) : w217210 M γ.1 1 := (((w229411 D M).1 γ).1 h).2
theorem w784756 (h : γ ∈ D.w499190 N) (c : w217210 M γ.1 1) : γ ∈ D.w499190 M := Subgroup.subset_closure ⟨(((w229411 D N).1 γ).1 h).1, c⟩
theorem w508714 (h : γ ∈ D.w499190 M) : ∃ d, w940399 D D d (w277309 γ.1) := w535198 ((w229411 D M).2 γ (((w229411 D M).1 γ).1 h).1)
theorem w728312 {B : w427199 D.n ℤ} (h : D.v463352 D (w277309 B)) (c : w217210 M B 1) : ∃ γ ∈ D.w499190 M, γ.1 = B := by
  obtain ⟨β, a, -⟩ := w786551 h.1 rfl
  have k := congrArg det (w954675.w825663 h.2.2.1 a)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (w084195 D.mem), ← Int.cast_det, ← Int.cast_mul] at k
  obtain ⟨γ, rfl⟩ := (isUnit_iff_isUnit_det B).2 (.of_mul_eq_one _ (Int.cast_eq_one.1 k))
  refine ⟨γ, Subgroup.subset_closure ⟨⟨fun x => w096662 ?_, ?_⟩, c⟩, rfl⟩
  · rw [w418333, w418333, w762510, w762510, w680328]; exact h.2.2.1 _
  · rw [← v286093.w555126]; exact (v473848 D D _ h).1
theorem w661364 {n : ℕ} {A B U : w427199 n ℤ} (e : A * B = 1) (c : w217210 M U 1) : w217210 M (A * (U * B)) 1 := by
  simpa [e] using w587449 (w608540 (A := A)) (w587449 c (w608540 (A := B)))
theorem w456559 {n : ℕ} {A : w427199 n ℤ} (c : w217210 M A 1) (e : ℕ) : w217210 M (A ^ e) 1 := by
  induction e with
  | zero => rw [pow_zero]; exact w608540
  | succ e a => simpa [pow_succ] using w587449 a c
theorem w599583 {n : ℕ} {A B : w427199 n ℤ} (a : w217210 M A 1) (c : w217210 M (A * B) 1) : w217210 M B 1 := by
  simpa using w917721 (w125699 (w587449 a (w608540 (A := B)))) c
theorem w722621 {n : ℕ} (a : M ∈ w015331 n p) (b : N ∈ w015331 n p) : M * N ∈ w015331 n p :=
  ⟨Nat.mul_pos a.1 b.1, fun l h d => (h.dvd_mul.1 d).elim (a.2 l h) (b.2 l h)⟩
theorem w619242 {n : ℕ} (a : M ∈ w015331 n p) (j : ℕ) : M ^ j ∈ w015331 n p := ⟨pow_pos a.1 j, fun l h d => a.2 l h (h.dvd_of_dvd_pow d)⟩
theorem w336578 (n : ℕ) (h : 0 < Q) : w274932 fun p _ => Q ∈ w015331 n p :=
  ⟨∏ l ∈ Q.primeFactors, l * Nat.card (GL (Fin n) (ZMod l)), Finset.prod_pos fun l m =>
    haveI := Fact.mk (Nat.prime_of_mem_primeFactors m); Nat.mul_pos (NeZero.pos l) Nat.card_pos,
    fun _ _ k _ _ => ⟨h, fun l a b c => k (c.trans (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.2 ⟨a, b, h.ne'⟩)))⟩⟩
theorem v121985 {n : ℕ} (hp : p.Prime) (a : M ∈ w015331 n p) {A B : w427199 n ℤ} (c : w217210 M (A * B) 1) : ∃ e, ¬ p ∣ e ∧ w217210 M (A ^ e) 1 := by
  induction M using induction_on_primes with
  | zero => exact absurd a.1 (lt_irrefl 0)
  | one => exact ⟨1, hp.not_dvd_one, fun _ _ => one_dvd _⟩
  | prime_mul l M lp ih =>
    obtain ⟨e, e1, e2⟩ := ih ⟨Nat.pos_of_mul_pos_left a.1, fun q h d => a.2 q h (d.mul_left l)⟩ (w825642 (Dvd.intro_left _ rfl) c)
    have c' := w014140.1 (w825642 (Dvd.intro _ rfl) c)
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at c'
    have w694113 : w217210 l (A ^ Nat.card (GL (Fin n) (ZMod l))) 1 := w014140.2 ((map_pow (Int.castRingHom (ZMod l)).mapMatrix A _).trans
      ((congrArg Units.val (pow_card_eq_one' (x := Units.mkOfMulEqOne _ _ c'))).trans (map_one (Int.castRingHom (ZMod l)).mapMatrix).symm))
    by_cases q : l ∣ M
    · refine ⟨e * l, fun d => (hp.dvd_mul.1 d).elim e1 fun d => a.2 l lp (Dvd.intro _ rfl) (d.mul_right _), fun i j => ?_⟩
      rw [pow_mul, ← mul_geom_sum, mul_comm l, Nat.cast_mul, mul_apply]
      refine Finset.dvd_sum fun k _ => mul_dvd_mul (e2 i k) ?_
      simpa [Matrix.sum_apply] using dvd_add (Finset.dvd_sum fun t (_ : t ∈ Finset.range l) => w456559 (w825642 q e2) t k j)
        (dvd_mul_right (l : ℤ) ((1 : w427199 n ℤ) k j))
    · refine ⟨e * Nat.card (GL (Fin n) (ZMod l)), fun d => (hp.dvd_mul.1 d).elim e1 fun d => a.2 l lp (Dvd.intro _ rfl) (d.mul_left _),
        fun i j => ?_⟩
      rw [Nat.cast_mul]
      exact (Nat.isCoprime_iff_coprime.2 (lp.coprime_iff_not_dvd.2 q)).mul_dvd (by rw [pow_mul']; exact w456559 w694113 e i j)
        (by rw [pow_mul]; exact w456559 e2 _ i j)
theorem w377413 {x : ℤ} (d : ℕ) : 0 < d → (M : ℤ) ^ (d + 1) ∣ d * x → (M : ℤ) ∣ x := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro p h
    by_cases c : M.Coprime d
    · exact (Nat.isCoprime_iff_coprime.2 c).dvd_of_dvd_mul_left ((dvd_pow_self _ d.succ_ne_zero).trans h)
    obtain ⟨l, lp, a, e, rfl⟩ := Nat.Prime.not_coprime_iff_dvd.1 c
    have e0 := Nat.pos_of_mul_pos_left p
    have lt : e < l * e := (Nat.lt_mul_iff_one_lt_left e0).2 lp.one_lt
    refine ih e lt e0 ((pow_dvd_pow _ lt).trans ((mul_dvd_mul_iff_left (Nat.cast_ne_zero.2 lp.ne_zero)).1 ?_))
    rw [← mul_assoc, ← Nat.cast_mul]
    exact (pow_succ' (M : ℤ) _ ▸ mul_dvd_mul_right (Int.natCast_dvd_natCast.2 a) _).trans h

variable {C : D.v410370} {C' : D'.v410370} {σ : ℂ ≃+* ℂ} {u u' : ℕ → w427199 D.n ℤ}
theorem w555095 (m : C.w180751 σ y y' u) : w966720 u := (C.wf _ _ _ _ m).2.2.2.1
theorem w340245 {n : ℕ} {u : ℕ → w427199 n ℤ} (c : w966720 u) (p : 0 < N) (d : M ∣ N) : w217210 M (u M) 1 ↔ w217210 M (u N) 1 :=
  ⟨w917721 (w125699 (c M N p d)), w917721 (c M N p d)⟩
theorem w530497 (m : C.w180751 σ y y' u) (h : γ ∈ D.w499190 3) : C.w180751 σ y (v089970 γ y') fun N => γ.1 * u N := ((v674970 D (w964141 C) σ y y' u m).2.2.1 γ h).1
theorem w355095 {z : w295602 D.n ℝ} (m : C.w180751 σ y y' u) (m' : C.w180751 σ y z u') :
    ∃ β ∈ D.w499190 3, z = v089970 β y' ∧ ∀ N, 0 < N → w217210 N (u' N) (β.1 * u N) := by
  simpa using (v674970 D (w964141 C) σ y y' u m).2.1 1 (one_mem _) z u' ((v286093.v834731 y).symm ▸ m')
theorem w875217 (f : w978799) (m : C.w180751 σ y y' u) (m' : C.w180751 σ y y' u') (p : 0 < N) : w217210 N (u' N) (u N) := by
  obtain ⟨β, a, b, c⟩ := w355095 m m'
  simpa [f D β a _ (C.wf _ _ _ _ m).2.1 b.symm] using c N p
theorem w246875 (p : 0 < M) (d : 3 ∣ M) (z : σ (C.ζ M) = C.ζ M) (m : C.w180751 σ y y' u) (c : w217210 M (u M) 1) (i j) :
    σ (C.θ M y i / C.θ M y j) = C.θ M y' i / C.θ M y' j :=
  (map_div₀ σ _ _).trans (w772619 ((C.ex M σ p d z).2 _ _ _ m c).2.2 i j).symm
theorem w657491 (p : 0 < M) (d : 3 ∣ M) (z : σ (C.ζ M) = C.ζ M) (h : y ∈ D.X)
    (f : ∀ i j, σ (C.θ M y i / C.θ M y j) = C.θ M y i / C.θ M y j) : ∃ u, C.w180751 σ y y u ∧ w217210 M (u M) 1 := by
  obtain ⟨y', u, m, c⟩ := (C.ex M σ p d z).1 y h
  have h' := (C.wf _ _ _ _ m).2.1
  obtain ⟨j, n⟩ := Function.ne_iff.1 ((C.base M p d).1.model.ne y h)
  have e := fun i => (f i j).symm.trans (w246875 p d z m c i j)
  have n' : C.θ M y' j ≠ 0 := fun q => by simpa [q, show C.θ M y j ≠ 0 from n] using e j
  obtain ⟨γ, a, b⟩ := ((C.base M p d).1.sep y' h' y h).1 ⟨_, div_ne_zero n n', funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← e, div_mul_cancel₀ _ n]⟩
  exact ⟨_, by simpa only [← b] using w530497 m (w912113 d a), by simpa using w587449 (w751940 a) c⟩
theorem w320139 (w109143 : w810138.F.w410957) {x : ℂ} {S : Set ℂ} (c : S.Countable) (h : ∀ σ : ℂ ≃+* ℂ, (∀ a, IsAlgebraic ℚ a → σ a = a) → σ x ∈ S) :
    IsAlgebraic ℚ x := IsAlgebraic.restrictScalars ℚ (show IsAlgebraic w340002 x from (w109143 w810138.F.w340002 ((Algebraic.countable ℚ ℂ).mono fun _ a =>
  mem_algebraicClosure_iff.1 a).to_subtype).2.1 x (c.mono fun _ ⟨σ, s, e⟩ => e ▸ h σ fun a k => s a (mem_algebraicClosure_iff.2 k)))
theorem w179442 (w109143 : w810138.F.w410957) (p : 0 < M) (d : 3 ∣ M) (h : w851393 C y) (i j) : IsAlgebraic ℚ (C.θ M y i / C.θ M y j) :=
  haveI : Countable (w427199 D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  haveI : Countable (w473129 D.n) := Units.val_injective.countable
  w320139 w109143 (Set.countable_range fun γ : w473129 D.n => C.θ M (v089970 γ y) i / C.θ M (v089970 γ y) j) fun σ s => by
    obtain ⟨u, m, -⟩ := w657491 three_pos dvd_rfl (s _ (C.base 3 three_pos dvd_rfl).2) h.1 fun i j => s _ (h.2 i j)
    obtain ⟨y', v, m', c⟩ := (C.ex M σ p d (s _ (C.base M p d).2)).1 y h.1
    obtain ⟨β, -, rfl, -⟩ := w355095 m m'
    exact ⟨β, (w246875 p d (s _ (C.base M p d).2) m' c i j).symm⟩

theorem v481252 (fn : w365847) {α₁ : w892880 D'.n D.n ℚ} {u₀ : ℕ → w427199 D.n ℤ} {v v₀ v₁ : ℕ → w427199 D'.n ℤ} {z : w295602 D'.n ℝ} (h : w940399 D D' d α)
    (h₁ : w940399 D D' N α₁) (p : 0 < M) (t : 3 ∣ M) (c₀ : w966720 u₀) (c₁ : w966720 v₁) (i : v080706 v₀ * v080706 v₁ = 1) (l : v080706 v₀ * w693447 α = w693447 α₁ * v080706 u₀)
    (m : C.w180751 σ y y' u) (m' : C'.w180751 σ (v159054 α y) z v) (a : w217210 (M * d ^ 2) (u (M * d ^ 2)) (u₀ (M * d ^ 2))) (b : w217210 M (v M * v₁ M) 1) :
    ∃ w, C'.w180751 σ (v159054 α y) (v159054 α₁ y') w ∧ w502244 u w α α₁ ∧ w217210 M (w M) (v M) := by
  obtain ⟨β, hb, li, rfl⟩ := fn D D' C C' σ α y y' z u v h.2.1 m m'
  obtain ⟨u', w, -⟩ := (v674970 D (w964141 C) σ _ _ u m).1
  obtain ⟨v', w', -⟩ := (v674970 D' (w964141 C') σ _ _ v m').1
  obtain ⟨α', k, -, w475049⟩ := w790773 h
  obtain ⟨β₁, j, w630743, -⟩ := w790773 h₁
  obtain ⟨A, eA⟩ := w274327 h
  obtain ⟨B, eB⟩ := w274327 k
  obtain ⟨_, hc⟩ := w138600 j (w535198 ⟨((w095186 D D' u u' v v' α w w').1 β li).1.trans (w285445 h).1, (w285445 h).2.1, hb⟩).choose_spec
  rw [w394899 w.c w'.c] at li
  have q := Nat.mul_pos p (pow_pos h.1 2)
  have co := (w'.c.mul (((w966720.const A).mul (w.symm.c.mul c₀)).mul (.const B))).mul c₁
  have e1 : w693447 β = v080706 v * (w693447 α * v080706 u') := by rw [← Matrix.mul_assoc, li, Matrix.mul_assoc, w.i, Matrix.mul_one]
  have e2 : w693447 β₁ = v080706 u₀ * (w693447 α' * v080706 v₁) := by
    rw [← Matrix.one_mul (v080706 u₀), ← w035830, ← w630743, w700150, Matrix.mul_assoc (w693447 β₁), ← l, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc (w693447 α), ← w700150, w475049, w035830, Matrix.one_mul, i, Matrix.mul_one]
  have w694113 : v080706 (fun N => v N * (A * (u' N * u₀ N) * B) * v₁ N) = w693447 (((d ^ 2 : ℕ) : ℚ) • (β * β₁)) := by
    simp only [w001372, w302944, eA, eB, map_smul, w700150, e1, e2, Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul, smul_smul, pow_two,
      Nat.cast_mul]
  obtain ⟨G, w659517⟩ := w490111 co w694113
  have w085426 : A * (1 : w427199 D.n ℤ) * B = ((d ^ 2 : ℕ) : ℤ) • (1 : w427199 D'.n ℤ) := by rw [Matrix.mul_one, w627149 eA eB w475049]
  have g := w917721 (w125699 ((w545402 co (.const G)).2 (by rw [w694113, w659517, w302944]) _ q)) (w587449 (w587449 w608540 (w587449 (w587449 w608540
    (w917721 (w587449 w608540 (w125699 a)) (w.inv _ q).1)) w608540)) w608540)
  rw [w085426, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at g
  choose Z w512847 using g
  have w033666 : w277309 (v (M * d ^ 2) * v₁ (M * d ^ 2) + (M : ℤ) • of Z) = β * β₁ := (v745273 (pow_pos h.1 2)).1 (by
    rw [w659517]; ext i j
    have := congrArg (Int.cast : ℤ → ℚ) (w512847 i j)
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.add_apply, of_apply] at this ⊢
    push_cast at this ⊢; linear_combination -this)
  obtain ⟨γ, g1, g2⟩ := w728312 (M := M) (w033666 ▸ w285445 hc) (w917721 (fun i j => by rw [add_sub_cancel_left]; exact Dvd.intro _ rfl)
    (w917721 (w125699 ((w'.c.mul c₁) M _ q (Dvd.intro _ rfl))) b))
  have w574061 : w277309 γ⁻¹.1 * β = α₁ := by
    rw [← Matrix.mul_one β, ← w630743, ← Matrix.mul_assoc β, ← w033666, ← g2, ← Matrix.mul_assoc, (w619373 γ).2, Matrix.one_mul]
  have n := w530497 m' (inv_mem (w912113 t g1))
  rw [← w149260] at n
  refine ⟨_, (w574061 ▸ w354353 _ β y' :).symm ▸ n, (w394899 w.c (w555095 n)).2 ?_, by simpa using w587449 (w751940 (inv_mem g1)) w608540⟩
  rw [w001372, w302944, Matrix.mul_assoc, li, ← Matrix.mul_assoc, ← w700150, w574061]
theorem move (fn : w365847) : w042696 := by
  intro D D' C C' σ d α y y' u h z m c
  obtain ⟨_, v, m', c'⟩ := (C'.ex 3 σ three_pos dvd_rfl z).1 _ (h.2.1.2 y (C.wf _ _ _ _ m).1)
  obtain ⟨w, a, l, -⟩ := v481252 fn (v₀ := fun _ => 1) h h three_pos dvd_rfl (.const 1) (.const 1) (by simp [w762015]) (by simp [w762015]) m m' c
    (by simpa using c')
  refine ⟨w, a, l, fun Q q k j => ?_⟩
  obtain ⟨β, b, -, w583709⟩ := w790773 h
  obtain ⟨A, eA⟩ := w274327 h
  obtain ⟨B, eB⟩ := w274327 b
  rw [w394899 (w555095 m) (w555095 a)] at l
  have t := pow_pos q (j * (d ^ 2 + 1))
  have e := w917721 ((w660785 (w555095 m) (w555095 a)).2 (by rw [eA, map_smul, Matrix.mul_smul, Matrix.smul_mul, l]) _ t) (w587449 w608540 (k _))
  refine (w340245 (w555095 a) t (pow_dvd_pow _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))).2 fun r s => w377413 _ (pow_pos h.1 2) ?_
  have := w587449 e (w608540 (A := B)) r s
  rwa [Matrix.mul_one, Matrix.mul_assoc, ← sub_one_mul, w627149 eA eB w583709,
    Matrix.mul_smul, Matrix.mul_one, Nat.cast_pow, pow_mul, ← Nat.cast_pow] at this

variable {V : ValuationSubring ℂ} {s : Finset ℂ}
theorem w061898 {s' : Finset ℂ} (l : s ⊆ s') (h : w265173 V C Q s y) : w265173 V C Q s' y := ⟨h.1, fun σ i k => h.2 σ i fun a m => k a (l m)⟩
theorem w396265 (w109143 : w810138.F.w410957) (w097175 : w042696) (h : w940399 D D' d α) (q : 0 < Q) (z : C'.ζ 3 ∈ s) (n : w265173 V C Q s y)
    (k : ∀ σ u, (∀ a ∈ s, IsAlgebraic ℚ a → σ a = a) → C.w180751 σ y y u → (∀ j, w217210 (Q ^ j) (u (Q ^ j)) 1) → w217210 (3 * d ^ 2) (u (3 * d ^ 2)) 1) :
    w265173 V C' Q s (v159054 α y) := by
  have p := Nat.mul_pos three_pos (pow_pos h.1 2)
  have z' := (C'.base 3 three_pos dvd_rfl).2
  refine ⟨⟨h.2.1.2 y n.1.1, fun i j => w320139 w109143 (Set.countable_singleton (C'.θ 3 (v159054 α y) i / C'.θ 3 (v159054 α y) j)) fun σ f => ?_⟩, fun σ i f => ?_⟩
  · obtain ⟨u, m, c⟩ := w657491 p (Dvd.intro _ rfl) (f _ (C.base _ p (Dvd.intro _ rfl)).2) n.1.1 fun i j =>
      f _ (w179442 w109143 p (Dvd.intro _ rfl) n.1 i j)
    obtain ⟨v, m', -⟩ := w097175 D D' C C' σ d α y y u h (f _ z') m c
    exact w246875 three_pos dvd_rfl (f _ z') m' (C'.wf _ _ _ _ m').2.2.1 i j
  · obtain ⟨u, m, c⟩ := n.2 σ i f
    obtain ⟨v, m', -, e⟩ := w097175 D D' C C' σ d α y y u h (f _ z z') m (k σ u f m c)
    exact ⟨v, m', e Q q c⟩
open Classical in
def w992543 (C : D.v410370) (M : ℕ) (y : w295602 D.n ℝ) : Finset ℂ :=
  insert (C.ζ M) (Finset.univ.image fun a : _ × _ => C.θ M y a.1 / C.θ M y a.2)
theorem w862610 (w109143 : w810138.F.w410957) (p : 0 < M) (d : 3 ∣ M) (h : w851393 C y) (f : ∀ a ∈ w992543 C M y, IsAlgebraic ℚ a → σ a = a) :
    ∃ u, C.w180751 σ y y u ∧ w217210 M (u M) 1 := by
  classical
  exact w657491 p d (f _ (by simp [w992543]) (C.base M p d).2) h.1 fun i j => f _ (by simp [w992543]) (w179442 w109143 p d h i j)

end w581521.w701186
