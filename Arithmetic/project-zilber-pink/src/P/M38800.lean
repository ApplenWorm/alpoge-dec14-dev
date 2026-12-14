import P.M79169

set_option autoImplicit false
noncomputable section
namespace w581521.w568236
open Filter PowerSeries Matrix Nat
variable {R A n : Type} [CommRing R] [CommRing A] [Fintype n] [DecidableEq n] {m p : ℕ}
attribute [local instance 10000] Ring.toIntAlgebra AddCommGroup.toIntModule

abbrev v357555 (j : Fin m) : Fin m → ℕ := Pi.single j 1
abbrev w622489 {B : Type} [CommRing B] (c : Matrix n n ℤ) : Matrix n n B := c.map Int.cast
theorem v498322 (I : Fin m → ℕ) : I = 0 ∨ (∃ j, I = Pi.single j 1) ∨ ∃ i j K, I = K + v357555 i + v357555 j := by
  have k : ∀ I : Fin m → ℕ, I = 0 ∨ ∃ j K, I = K + Pi.single j 1 := fun I => (em _).imp_right fun h =>
    (Function.ne_iff.1 h).imp fun j l => ⟨I - Pi.single j 1, funext fun i => by
      have : I j ≠ 0 := l
      by_cases r : i = j <;> simp [r]; omega⟩
  refine (k I).imp_right fun ⟨j, K, e⟩ => (k K).imp (fun z => ⟨j, by rw [e, z, zero_add]⟩) fun ⟨i, L, z⟩ => ⟨i, j, L, z ▸ e⟩
namespace w727035
variable (F : w727035 A) (u : Fin m → A) (a : (Fin m → ℕ) → A)
theorem w127881 (I K : Fin m → ℕ) : w097175 u (I + K) = w097175 u I * w097175 u K := by simp [w097175, pow_add, Finset.prod_mul_distrib]
theorem w825655 (j : Fin m) : w097175 u (Pi.single j 1) = u j :=
  (Finset.prod_eq_single j (fun i _ e => by simp [e]) (by simp)).trans (by simp)
theorem w078988 (j : Fin m) : F.co (Pi.single j 1) = F.π := by
  simpa [Pi.single_apply, apply_ite factorial] using F.w734129 (Pi.single j 1)
theorem w705219 : F.π ∣ F.S u a - a 0 := F.w687699.elim fun _ r => ⟨_, sub_eq_of_eq_add' (F.w836908 r.1 u a r.2)⟩
theorem first {𝔟 : Ideal A} {k : ℕ} (l : F.J k ≤ 𝔟) (h : ∀ i j K r, F.co (K + v357555 i + v357555 j) = F.π * r →
    r * (u i * u j) ∈ 𝔟) : ∃ e ∈ 𝔟, F.S u a = a 0 + F.π * (∑ j, u j * a (Pi.single j 1) + e) := by
  obtain ⟨ρ, r1, r2⟩ := F.w687699 (m := m)
  have n : ∀ (K : Fin m → ℕ) j, K + Pi.single j 1 ≠ 0 := fun K j e => by simpa using congrFun e j
  refine ⟨_, (F.w768747 r1 u a).v509008 l (s := Finset.univ.image fun j => Pi.single j 1) fun I t => ?_, ?_⟩
  · rcases v498322 I with rfl | ⟨j, rfl⟩ | ⟨i, j, K, rfl⟩
    · rw [F.reg _ ((r2 0).symm.trans (if_pos rfl)), zero_mul]; exact zero_mem _
    · exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ j)) t
    · convert 𝔟.mul_mem_right (w097175 u K * a (K + v357555 i + v357555 j)) (h i j K _ ((if_neg (n _ j)).symm.trans (r2 _))) using 1
      rw [w127881, w127881, w825655, w825655]; ring
  have o : ∀ j, ρ (Pi.single j 1) = 1 := fun j => sub_eq_zero.1 (F.reg _ (by
    rw [mul_sub, ← r2, if_neg (by simpa using n 0 j), w078988]; simp))
  rw [F.w836908 r1 u a r2, Finset.sum_image fun i _ j _ e => by_contra fun c => by simpa [c] using congrFun e i]
  simp only [o, w825655, one_mul, add_sub_cancel]
theorem w294927 {𝔦 : Ideal A} (h : F.π ∈ 𝔦) (q : ∀ j, F.q (j + 1) ∈ 𝔦) (i j : Fin m) (K : Fin m → ℕ) (r : A)
    (e : F.co (K + v357555 i + v357555 j) = F.π * r) : r ∈ 𝔦 := by
  rw [co, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Pi.add_apply, show v357555 j j = 1 by simp, v078156, mul_assoc, ← sub_eq_zero,
    ← mul_sub] at e
  rw [← sub_eq_zero.1 (F.reg _ e)]
  by_cases c : i = j
  · exact 𝔦.mul_mem_right _ (by simpa [c] using q _)
  · refine 𝔦.mul_mem_left _ (Ideal.prod_mem _ (Finset.mem_erase.2 ⟨c, Finset.mem_univ i⟩) ?_)
    simpa [c, v078156] using 𝔦.mul_mem_right _ h
theorem w631144 {r : A} (g : ∀ a, r * a = 0 → a = 0) (d : ∀ I, r ∣ F.co I * a I)
    (n : ∀ k, ∀ᶠ I : Fin m → ℕ in cofinite, ∃ z ∈ F.J k, F.co I = r * z) : r ∣ F.S u a := by
  obtain ⟨b, w747348, w583709⟩ := F.v375454 (a := fun I => F.co I * (w097175 u I * a I)) g (fun I => by
    rw [mul_left_comm]; exact (d I).mul_left _) fun k => (n k).mono fun I ⟨z, l, e⟩ =>
      ⟨_, Ideal.mul_mem_right _ _ l, by rw [e, mul_assoc]⟩
  obtain ⟨c, hc⟩ := F.w619158 _ b w747348
  exact ⟨c, F.v584265 (F.w496833 u a) (by simpa only [← w583709] using hc.mul r)⟩
end w727035
namespace w915899
open w727035
variable (a : w915899 R n m) (F : w727035 A) (x : R →+* A) (u : Fin m → A)
def w324956 : List (Fin m) → Matrix n n R
  | [] => 1
  | i :: l => (w324956 l).map (a.d i) + w324956 l * a.B i
theorem w800080 (c b : n) : a.Y F x u c b = F.S u fun I => x (a.w324956 (v333374 I) c b) := by
  have : ∀ l : List (Fin m), (l.map a.o097893).prod (Pi.single c 1) = a.w324956 l c := fun l => by
    induction l with
    | nil => exact funext fun i => by by_cases e : c = i <;> simp [w324956, e, one_apply]
    | cons i l ih => exact (congrArg (a.o097893 i) ih).trans rfl
  exact congrArg (F.S u) (funext fun I => congrArg x (congrFun (this (v333374 I)) b))
theorem w880083 {W : Type} [AddCommGroup W] {D : Fin m → AddMonoid.End W} (h : ∀ i j, Commute (D i) (D j)) (j : Fin m) :
    w857491 D (Pi.single j 1) = D j := by simpa [w451870] using w571527 h 0 j
theorem w991579 : (∀ f, F.π ∣ a.v685860 F x u f - x f) ∧ ∀ i j, F.π ∣ (a.Y F x u - 1) i j :=
  ⟨fun f => by simpa only [w451870] using! F.w705219 u fun I => x (w857491 a.v426578 I f), fun i j => by
    rw [← a.w536150 F x, Matrix.sub_apply, w800080, w800080, v834778]; exact F.w705219 _ _⟩
theorem w460581 {𝔟 : Ideal A} {k : ℕ} (l : F.J k ≤ 𝔟) (h : ∀ i j K r, F.co (K + v357555 i + v357555 j) = F.π * r →
    r * (u i * u j) ∈ 𝔟) : (∀ f, ∃ e ∈ 𝔟, a.v685860 F x u f = x f + F.π * (∑ j, u j * x (a.d j f) + e)) ∧
      ∃ e : Matrix n n A, (∀ i j, e i j ∈ 𝔟) ∧ a.Y F x u = 1 + F.π • (∑ j, u j • (a.B j).map x + e) := by
  refine ⟨fun f => by simpa only [w451870, w880083 a.v989340] using! F.first u (fun I => x (w857491 a.v426578 I f)) l h, ?_⟩
  choose e e1 e2 using fun c b => F.first u (fun I => la x b (w857491 a.o097893 I (Pi.single c 1))) l h
  refine ⟨of e, e1, Matrix.ext fun c b => (e2 c b).trans ?_⟩
  by_cases r : c = b <;> simp [w451870, w880083 a.v821721, la, w205719, Matrix.sum_apply, r, one_apply, mul_add]
theorem w461516 (c : n → Matrix n n ℤ) (h : ∀ i k, a.B i * w622489 (c k) - w622489 (c k) * a.B i = ∑ l, a.B i l k • w622489 (c l))
    (k : n) : a.Y F x u * w622489 (c k) = (∑ l, a.Y F x u l k • w622489 (c l)) * a.Y F x u := by
  obtain ⟨-, a2⟩ := a.w643127 (u := v458770 u) (x := C.comp x) F.w726233 (α := 0) fun f => (w317989 _).trans (by simp)
  obtain ⟨-, w560602⟩ := a.w813827 F.w240283 (x := C.comp x) (x' := x) (w407814 (u := u)) fun _ => w226109 _
  obtain ⟨-, w142267⟩ := a.w813827 F.w633870 (x := C.comp x) (x' := x) (w114934 (u := u)) fun _ => F.w194685 _
  simp only [Pi.zero_apply, zero_add, zero_smul, Finset.sum_const_zero, mul_zero, sub_zero] at a2
  generalize a.Y F.w603763 (C.comp x) (v458770 u) = P at *
  generalize a.v685860 F.w603763 (C.comp x) (v458770 u) = τ at *
  obtain ⟨β, hβ⟩ : ∃ β, ∑ j, (F.w603763.π * v608009 (v458770 u j)) • (a.B j).map τ = β := ⟨_, rfl⟩
  have b : ∀ k, ∑ l, β l k • w622489 (c l) = β * w622489 (c k) - w622489 (c k) * β := fun k => by
    simp only [← hβ, Matrix.sum_apply, Finset.sum_smul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      smul_mul_assoc, mul_smul_comm, ← smul_sub]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Matrix.ext fun r s => ?_
    have := congrArg τ (congrFun (congrFun (h j k) r) s)
    simp only [Matrix.sub_apply, mul_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, map_sub, map_sum, map_mul, map_intCast,
      smul_eq_mul, mul_assoc, ← Finset.mul_sum] at this ⊢
    rw [this]
  have r : ∀ {Γ : Subring (A⟦X⟧ × A)} {Q : Matrix n n A}, (∀ i j, (P i j, Q i j) ∈ Γ) → ∀ i j,
      ((P * w622489 (B := A⟦X⟧) (c k)) i j, (Q * w622489 (B := A) (c k)) i j) ∈ Γ ∧ (((∑ l, P l k • w622489 (B := A⟦X⟧) (c l)) * P) i j,
        ((∑ l, Q l k • w622489 (B := A) (c l)) * Q) i j) ∈ Γ := fun {Γ Q} t i j =>
    ⟨w581616 t (fun i j => intCast_mem Γ (c k i j)) i j, w581616 (fun i j => by
      rw [Matrix.sum_apply, Matrix.sum_apply, prod_mk_sum]
      exact sum_mem fun l _ => mul_mem (t l k) (intCast_mem Γ (c l i j))) t i j⟩
  have z : (P * w622489 (c k) - (∑ l, P l k • w622489 (c l)) * P).map v608009 =
      β * (P * w622489 (c k) - (∑ l, P l k • w622489 (c l)) * P) := by
    rw [Matrix.map_sub _ (map_sub (v608009 (A := A))), w759003, w759003, show (w622489 (c k)).map (v608009 (A := A)) = 0 from
      Matrix.ext fun i j => (v608009 (A := A)).map_intCast (c k i j), show (∑ l, P l k • w622489 (c l)).map v608009 = ∑ l, P.map v608009 l k • w622489 (c l) by
        ext i j : 2; simp [Matrix.sum_apply, mul_comm], a2, hβ]
    simp only [mul_apply (M := β), Finset.sum_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm (β _ _), mul_smul, ← Finset.smul_sum, b, smul_sub, Finset.sum_sub_distrib, sub_mul, mul_sub,
      Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_zero, add_zero, sub_add_cancel]
  refine Matrix.ext fun i j => F.w122193 (r w142267 i j).1 (r w142267 i j).2 (F.v665726
    (g := fun i => (P * w622489 (c k) - (∑ l, P l k • w622489 (c l)) * P : Matrix n n A⟦X⟧) i j) (fun i => ?_) (fun I s i => ?_) i)
  · refine Eq.trans (sub_mem (r w560602 i j).1 (r w560602 i j).2) ?_
    simp [w536150, one_apply]
  · exact (congrArg (· ∈ I) (congrFun (congrFun z i) j)).mpr (sum_mem fun c _ => I.mul_mem_left _ (s c))
end w915899

section
variable {I : Ideal A} [IsAdicComplete I A] (hp : p.Prime) (w584435 : (p : A) ∈ I)
theorem w329248 {a b : A} (h : IsUnit a) (l : b ∈ I) : IsUnit (a + b) := by
  obtain ⟨w, rfl⟩ := h
  simpa [mul_add, mul_left_comm w.1, add_comm] using
    w.isUnit.mul (Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot I l) w⁻¹.1)
include w584435 in
theorem w528742 {k : ℕ} (h : k.Coprime p) : IsUnit (k : A) := by
  obtain ⟨a, b, e⟩ := (isCoprime_iff_coprime.2 h).intCast (R := A)
  rw [Int.cast_natCast, Int.cast_natCast] at e
  exact isUnit_of_mul_isUnit_right (eq_add_neg_of_add_eq e ▸ w329248 isUnit_one (neg_mem (I.mul_mem_left b w584435)))
include hp w584435
theorem v032665 {k : ℕ} (h : k ≠ 0) : ∃ w : Aˣ, (k : A) = p ^ k.factorization p * w :=
  ⟨(w528742 w584435 (coprime_ordCompl hp h).symm).unit, by
    rw [IsUnit.unit_spec, ← cast_pow, ← cast_mul, ordProj_mul_ordCompl_eq_self]⟩
theorem w255917 (o : p ≠ 2) (k : ℕ) : ∃ (v : ℕ) (w : Aˣ), 2 * v ≤ k ∧ ((k + 1)! : A) = p ^ v * w := by
  obtain ⟨w, e⟩ := v032665 hp w584435 (factorial_ne_zero (k + 1))
  refine ⟨_, w, ?_, e⟩
  have := Fact.mk hp
  have := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (Nat.add_one_ne_zero k)
  have := Nat.mul_le_mul_right (padicValNat p (k + 1)!) (show 2 ≤ p - 1 by have := hp.two_le; omega)
  rw [factorization_def _ hp]; omega
def w214205 (r : IsRegular (p : A)) {π : A} (g : IsRegular π) {q : ℕ → A} (h : ∀ j, (j + 1)! • q j = π ^ j)
    (z : ∀ k, ∀ᶠ j in atTop, q j ∈ I ^ k) : w727035 A where
  J := (I ^ ·)
  haus _ := w809764
  w619158 _ _ := w858617
  w589363 k a e := (v032665 hp w584435 k.succ_ne_zero).elim fun w t => ((r.pow _).mul w.isRegular).2
    ((congrArg (a * ·) (t.symm.trans (cast_succ k))).trans (e.trans (zero_mul _).symm))
  π := π
  reg a e := g.1 (by simpa using e)
  q := q
  hq := h
  w814753 k := cofinite_eq_atTop ▸ z k
theorem v592540 (o : p ≠ 2) : ∃ q : ℕ → A, ∀ j, (j + 1)! • q j = (p : A) ^ j ∧ (p : A) ^ ((j + 1) / 2) ∣ q j := by
  choose v w h e using w255917 hp w584435 o
  exact ⟨fun j => p ^ (j - v j) * (w j)⁻¹.1, fun j => ⟨by
    rw [nsmul_eq_mul, e, mul_mul_mul_comm, Units.mul_inv, mul_one, ← pow_add, add_tsub_cancel_of_le (by have := h j; omega)],
    (pow_dvd_pow _ (by have := h j; omega)).mul_right _⟩⟩
omit hp w584435 in
theorem w053241 (G : (n → A) → n → A) {L : Matrix n n A} (hL : IsUnit L.det)
    (h : ∀ k u z, (∀ i, z i ∈ I ^ k) → ∀ i, (G (u + z) - G u - L *ᵥ z) i ∈ I ^ (k + 1)) : ∃! u, G u = 0 := by
  have mv : ∀ k (M : Matrix n n A) z, (∀ i, z i ∈ I ^ k) → ∀ i, (M *ᵥ z) i ∈ I ^ k := fun k M z t i =>
    sum_mem fun j _ => Ideal.mul_mem_left _ _ (t j)
  obtain ⟨s, hs⟩ : ∃ s : ℕ → n → A, ∀ k, s (k + 1) = s k + -L⁻¹ *ᵥ G (s k) := ⟨Nat.rec 0 fun _ u => u + -L⁻¹ *ᵥ G u, fun _ => rfl⟩
  have g : ∀ k i, G (s k) i ∈ I ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have := h k (s k) _ (mv k (-L⁻¹) _ ih)
      rwa [← hs, mulVec_mulVec, mul_neg, mul_nonsing_inv _ hL, neg_mulVec, one_mulVec, sub_neg_eq_add, sub_add_cancel] at this
  choose u hu using fun i => IsPrecomplete.prec (I := I) inferInstance (f := fun k => s k i) fun {k l} t => by
    induction t with
    | refl => rfl
    | step t ih => exact ih.trans (SModEq.sub_mem.2 (by simpa [hs] using Ideal.pow_le_pow_right t (mv _ _ _ (g _) i))).symm
  refine existsUnique_of_exists_of_unique ⟨u, funext fun i => w809764 (I := I) fun k => ?_⟩ fun v w w573381 hw =>
    (sub_eq_zero.1 (funext fun i => w809764 (I := I) fun k => ?_)).symm
  · have t : ∀ i, (u - s k) i ∈ I ^ k := fun i => by simpa using SModEq.sub_mem.1 (hu i k).symm
    simpa using add_mem (add_mem (Ideal.pow_le_pow_right k.le_succ (h k (s k) _ t i)) (mv k L _ t i)) (g k i)
  · induction k generalizing i with
    | zero => simp
    | succ k ih => simpa [w573381, hw, nonsing_inv_mul _ hL, neg_mulVec, mulVec_neg] using mv _ (-L⁻¹) _ (h k v _ ih) i
end
theorem w508707 {I : Ideal A} (h : IsNilpotent I) : IsAdicComplete I A := by
  obtain ⟨N, h⟩ := h
  have e : ∀ k, N ≤ k → I ^ k • (⊤ : Submodule A A) = ⊥ := fun k l => by rw [pow_eq_zero_of_le l h]; simp
  exact { haus' := fun x t => SModEq.bot.1 (e N le_rfl ▸ t N)
          prec' := fun f t => ⟨f N, fun k => (le_total k N).elim t fun l => by
            have := t l
            rw [e _ le_rfl, SModEq.bot] at this
            rw [this]⟩ }
variable (p) in
def w862183 (t : Fin m → R) : Prop := ∀ (B : Type) [CommRing B] (I : Ideal B), IsAdicComplete I B → (p : B) ∈ I →
  ∀ (x : R →+* B) (τ : Fin m → B), (∀ i, τ i - x (t i) ∈ I) → ∃! x' : R →+* B, (∀ f, x' f - x f ∈ I) ∧ ∀ i, x' (t i) = τ i
variable {t : Fin m → R} (e : w862183 p t) {I : Ideal A} (w584435 : (p : A) ∈ I) {x x' : R →+* A}
include e w584435
theorem w862183.ext [IsAdicComplete I A] (h : ∀ f, x' f - x f ∈ I) (k : ∀ i, x' (t i) = x (t i)) : x' = x :=
  (e A I ‹_› w584435 x _ fun i => h (t i)).unique ⟨h, fun _ => rfl⟩ ⟨fun _ => by simp, fun i => (k i).symm⟩
variable [IsHausdorff I A] {δ : R →+ A} (h : ∀ f g, δ (f * g) = x f * δ g + x g * δ f)
include h
open TrivSqZeroExt in
theorem w862183.w244202 (z : ∀ i, δ (t i) = 0) (f : R) : δ f = 0 := w809764 (I := I) fun k => by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have n : IsNilpotent (Ideal.Quotient.mk (I ^ k) p) :=
    ⟨k, by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow w584435 k)⟩
  generalize Ideal.Quotient.mk (I ^ k) = π at n
  obtain ⟨y, hy⟩ : ∃ y : R →+* DualNumber (A ⧸ I ^ k), ∀ f, y f = inl (π (x f)) + inr (π (δ f)) :=
    ⟨{ toFun f := inl (π (x f)) + inr (π (δ f))
       map_one' := by simp [show δ 1 = 0 by simpa using h 1 1]
       map_mul' f g := TrivSqZeroExt.ext (by simp) (by simp [h, mul_comm])
       map_zero' := by simp
       map_add' f g := TrivSqZeroExt.ext (by simp) (by simp) }, fun _ => rfl⟩
  have := w508707 (I := .span {(p : DualNumber (A ⧸ I ^ k)), DualNumber.eps}) ((Ideal.FG.isNilpotent_iff_le_nilradical
    (Submodule.fg_span (by simp))).2 (Ideal.span_le.2 (Set.pair_subset (mem_nilradical.2 (by
      simpa only [map_natCast] using n.map (inlHom _ _))) (mem_nilradical.2 ⟨2, (sq _).trans DualNumber.eps_mul_eps⟩))))
  simpa [hy] using congrArg (fun z : R →+* DualNumber (A ⧸ I ^ k) => (z f).snd) (e.ext (x' := y)
    (I := .span {(p : DualNumber (A ⧸ I ^ k)), DualNumber.eps}) (x := (inlHom _ _).comp (π.comp x))
    (Ideal.subset_span (.inl rfl)) (fun f => Ideal.mem_span_pair.2 ⟨0, inl (π (δ f)), TrivSqZeroExt.ext (by simp [hy])
      (by simp [hy])⟩) fun i => by simp [hy, z])
theorem w862183.v113546 {d : Fin m → w927134 R} (dt : ∀ i j, d i (t j) = if i = j then 1 else 0) (f : R) :
    δ f = ∑ j, δ (t j) * x (d j f) := sub_eq_zero.1 (e.w244202 w584435 (x := x) (δ := .mk' (fun f => δ f - ∑ j, δ (t j) * x (d j f))
  fun f g => by simp only [map_add, mul_add, Finset.sum_add_distrib]; ring) (fun f g => by
    simp only [AddMonoidHom.mk'_apply, h, Derivation.leibniz, smul_eq_mul, map_add, map_mul, mul_add, Finset.sum_add_distrib,
      mul_left_comm (δ _), ← Finset.mul_sum]
    ring) (fun i => by simp [dt, apply_ite x]) f)

end w581521.w568236
