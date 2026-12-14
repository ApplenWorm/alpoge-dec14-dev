import P.M38800
import P.M66537
import P.M98117

set_option autoImplicit false
noncomputable section
namespace w581521.w568236
open Matrix Filter w581521.w380013 w581521.w380013.w559729
open w692049 (w555103)
variable {n l m m' m'' p : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {Λ Λ' : w476069.v574918 l} {R R' R'' A A' : Type} [CommRing R] [CommRing R']
  [CommRing R''] [CommRing A] [CommRing A'] {a : w151962 n m R} {b : w151962 n m' R'} {I : Ideal A} {π : A} {x x' x'' : R →+* A}
  {Y Y' : w427199 n A} {u : Fin m → A}

variable (p H Λ a) in
structure w636364 : Prop where
  pad : w590302 p R
  w368920 : w862183 p a.t
  dt : ∀ i j, a.d i (a.t j) = if i = j then 1 else 0
  sub : ∀ i c, a.A i c ≠ 0 → H.wt c ∈ Λ
  w642268 : ∀ i j c, a.d i (a.A j c) - a.d j (a.A i c) = (ad H.L R (a.A i) *ᵥ a.A j) c
theorem w254398 (h : a.v364617 p H μ Λ) : w636364 p H Λ a := ⟨h.pad.1, h.w368920, h.dt, h.sub, h.w642268⟩
theorem w954568 (c : Fin m → A) : ad H.L A (∑ j, c j • fun r => x (a.A j r)) = ∑ j, c j • (ad H.L R (a.A j)).map x := by
  simp only [L.w963047, L.w758509, ← w600122]; rfl
theorem w660661 (f : A →+* A') {I' : Ideal A'} (l : I ≤ I'.comap f) (h : w568236 H a I x x' Y) :
    w568236 H a I' (f.comp x) (f.comp x') (Y.map f) := ⟨fun r => by simpa using l (h.1 r), h.2.elim fun q h =>
  ⟨f ∘ q, fun J => by simpa using congrArg f (h.1 J), fun k => (h.2 k).mono fun N t i j => by
    simpa [Matrix.sum_apply] using Ideal.le_comap_pow f k (Ideal.pow_right_mono l k (t i j))⟩⟩
theorem w126605 {c : w151962 n m'' R''} {d : w927134 A} {y z} (h : w373940 H a b d x y Y) (k : w373940 H b c d y z Y') :
    w373940 H a c d x z (Y' * Y) := by
  rw [w373940, w915899.w759003, ← mul_assoc, ← k, add_mul, mul_assoc Y' _ Y, ← h, mul_add, add_assoc, mul_assoc]
theorem w411717 {φ : A →+* A} {ψ : R →+* R} (h : Lift p φ) (k : Lift p ψ) : v974137 (.span {(p : A)}) (x.comp ψ) (φ.comp x) :=
  fun f => by simpa using sub_mem (h (x f)) (Ideal.mem_span_singleton.2
    (by simpa using map_dvd x (Ideal.mem_span_singleton.1 (k f))) : x (ψ f) - x f ^ p ∈ _)
theorem v011502 (f : A →+* A') : Ideal.span {(p : A)} ≤ (Ideal.span {(p : A')}).comap f :=
  (Ideal.span_singleton_le_iff_mem _).2 (by simp)
theorem w206300 (hp : p.Prime) (o : p ≠ 2) (h : w590302 p A) : w544874 p (.span {(p : A)}) (p : A) := by
  have := h.2
  obtain ⟨q, hq⟩ := v592540 hp (Ideal.mem_span_singleton_self (p : A)) o
  exact ⟨h.1, h.1, h.2, Ideal.mem_span_singleton_self _, Ideal.mem_span_singleton_self _, q, fun j => (hq j).1,
    fun j => Ideal.mem_span_singleton.2 ((dvd_pow_self _ (by omega)).trans (hq _).2), fun k =>
      (eventually_ge_atTop (2 * k)).mono fun j l => by
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact (pow_dvd_pow _ (by omega)).trans (hq j).2⟩
def v662648 (hp : p.Prime) (h : w544874 p I π) : w727035 A :=
  have := h.2.2.1
  w214205 hp h.2.2.2.1 h.1 h.2.1 h.2.2.2.2.2.choose_spec.1 h.2.2.2.2.2.choose_spec.2.2
namespace w636364
variable (o : w636364 p H Λ a)
include o
theorem v113546 [IsHausdorff I A] (w584435 : (p : A) ∈ I) (δ : w927134 A) (f : R) : δ (x f) = ∑ j, δ (x (a.t j)) * x (a.d j f) :=
  o.w368920.v113546 w584435 (δ := δ.toLinearMap.toAddMonoidHom.comp x) (fun f g => (congrArg δ (map_mul x f g)).trans (δ.leibniz _ _)) o.dt f
def v990159 : w915899 R (Fin n) m where
  d := a.d
  B i := ad H.L R (a.A i)
  w067924 i j f := have := o.pad.2
    sub_eq_zero.1 ((o.v113546 (x := .id R) (Ideal.mem_span_singleton_self _) ⁅a.d i, a.d j⁆ f).trans (by
      simp [Derivation.commutator_apply, o.dt, apply_ite (a.d _)]))
  w642268 i j := by
    have e : ∀ i j, (ad H.L R (a.A j)).map (a.d i) = ad H.L R (a.d i ∘ a.A j) := fun i j => by
      ext; simp [w158843, mul_comm]
    rw [e, e, add_comm _ (ad H.L R (a.A i) * _), ← sub_eq_sub_iff_add_eq_add, ← L.w550753, ← L.w343292]
    exact congrArg _ (funext (o.w642268 i j))
theorem w197430 : ∀ w, w380013.w324956 H a w = o.v990159.w324956 w
  | [] => rfl
  | i :: w => by rw [w380013.w324956, w197430 w]; rfl
theorem w933898 [IsHausdorff I A] (w584435 : (p : A) ∈ I) {η : R' →+* R} {Γ : w427199 n R}
    (h : ∀ i, w373940 H a b (a.d i) (.id R) η Γ) (d : w927134 A) : w373940 H a b d x (x.comp η) (Γ.map x) := by
  simp only [w373940, w954568, RingHom.id_apply, o.dt, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, RingHom.coe_id, Matrix.map_id] at h ⊢
  rw [show (Γ.map x).map d = ∑ j, d (x (a.t j)) • (Γ.map (a.d j)).map x by
    ext i j; simpa [Matrix.sum_apply] using o.v113546 w584435 d _, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [mul_smul_comm, ← smul_add, ← Matrix.map_mul, ← Matrix.map_add _ (map_add x), h, RingHom.comp_apply,
    o.v113546 w584435 d (η _), Finset.sum_smul]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.map_mul, ← smul_mul_assoc]
  congr 1; ext i j; simp [Matrix.sum_apply, Finset.mul_sum, mul_assoc]
theorem v905798 (F : w727035 A) : w231902 H Λ (o.v990159.Y F x u) := by
  have j : ∀ w, w467740 H Λ (o.v990159.w324956 w) := fun w => by
    induction w with
    | nil => exact w835229.2
    | cons i w ih => exact w467740.add (fun r s e => ih r s fun z => e ((congrArg (a.d i) z).trans (map_zero _)))
                      (ih.mul (w734571.ad (o.sub i)) fun _ s _ t => add_mem s t)
  have s : ∀ (B : Type) [CommRing B] (M : w427199 n B) k, ∑ l, M l k • w622489 (H.L.c l) = ad H.L B (M *ᵥ Pi.single k 1) :=
    fun B _ M k => by simp [ad]
  refine ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse ((o.v990159.w692588 o.dt (-u)).2.symm.trans
    (by rw [add_neg_cancel, w915899.w536150]))), fun v => ?_⟩, fun r c e =>
    by_contra fun z => e ((o.v990159.w800080 F x u r c).trans ((congrArg (F.S u) (funext fun J => (congrArg x
      (by_contra fun t => z (j _ r c t))).trans (map_zero x))).trans (map_zero _)))⟩
  have := o.v990159.w461516 F x u H.L.c fun i k => by
    rw [s, ← show ad H.L R (Pi.single k 1) = w622489 (H.L.c k) by simp [ad, Pi.single_apply]]; exact (L.w343292 _ _).symm
  simp only [s] at this
  conv_rhs => rw [pi_eq_sum_univ' v, mulVec_sum, L.w963047, Finset.sum_mul]
  simp only [mulVec_smul, L.w758509, smul_mul_assoc, ← this]
  simp only [ad, Finset.mul_sum, mul_smul_comm]
variable (hp : p.Prime) (h : w544874 p I π)
include hp h
theorem v233583 (w457948 : v974137 I x x') (hu : ∀ i, x' (a.t i) = x (a.t i) + π * u i) :
    o.v990159.v685860 (v662648 hp h) x u = x' ∧ ∀ Y, w568236 H a I x x' Y ↔ Y = o.v990159.Y (v662648 hp h) x u := by
  have := h.2.2.1
  have q : ∀ J, (∏ i, (J i).factorial) • ((v662648 hp h).co J * w727035.w097175 u J) = ∏ i, (x' (a.t i) - x (a.t i)) ^ J i := fun J => by
    rw [← smul_mul_assoc, w727035.w734129, ← Finset.prod_pow_eq_pow_sum, w727035.w097175, ← Finset.prod_mul_distrib]
    simp only [hu, add_sub_cancel_left, mul_pow]; rfl
  have t : ∀ k, ∀ᶠ N in atTop, w476069.w095252 (I ^ k) (o.v990159.Y (v662648 hp h) x u) (∑ J ∈ Fintype.piFinset fun _ => Finset.range N,
      ((v662648 hp h).co J * w727035.w097175 u J) • (w380013.w324956 H a (v333374 J)).map x) := fun k => eventually_all.2 fun i => eventually_all.2 fun j =>
    ((tendsto_atTop_finset_of_monotone (fun _ _ l => Fintype.piFinset_subset _ _ fun _ => Finset.range_mono l) fun J =>
      ⟨∑ i, J i + 1, Fintype.mem_piFinset.2 fun i => Finset.mem_range_succ_iff.2
        (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i))⟩).eventually
      ((v662648 hp h).w496833 u (fun J => x (o.v990159.w324956 (v333374 J) i j)) k)).mono fun N e => by
        simpa only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, w915899.w800080, o.w197430, smul_eq_mul,
          mul_assoc] using! e
  refine ⟨o.w368920.ext h.2.2.2.1 (fun f => by
    simpa using sub_mem (I.mem_of_dvd ((o.v990159.w991579 (v662648 hp h) x u).1 f) h.2.2.2.2.1) (w457948 f))
    fun i => (o.v990159.w138467 _ x u o.dt i).trans (hu i).symm, fun Y => ⟨fun ⟨_, q', e, s⟩ => ?_, fun e => e ▸ ⟨w457948, _, q, t⟩⟩⟩
  obtain rfl : q' = _ := funext fun J => (v662648 hp h).w215329 (Finset.prod_ne_zero_iff.2 fun i _ => (J i).factorial_ne_zero)
    ((e J).trans (q J).symm)
  exact Matrix.ext fun i j => sub_eq_zero.1 (w809764 (I := I) fun k => ((s k).and (t k)).exists.elim fun N c =>
    (congrArg (· ∈ I ^ k) (sub_sub_sub_cancel_right _ _ _)).mp (sub_mem (c.1 i j) (c.2 i j)))
theorem w415429 (w457948 : v974137 (.span {π}) x x') : ∃ u, (∀ i, x' (a.t i) = x (a.t i) + π * u i) ∧
    o.v990159.v685860 (v662648 hp h) x u = x' ∧ ∀ Y, w568236 H a I x x' Y ↔ Y = o.v990159.Y (v662648 hp h) x u := by
  choose u hu using fun i => Ideal.mem_span_singleton.1 (w457948 (a.t i))
  exact ⟨u, fun i => eq_add_of_sub_eq' (hu i), o.v233583 hp h (fun f => (Ideal.span_singleton_le_iff_mem _).2 h.2.2.2.2.1 (w457948 f))
    fun i => eq_add_of_sub_eq' (hu i)⟩
variable (w457948 : v974137 (.span {π}) x x')
include w457948
theorem w649965 : ∃! Y, w568236 H a I x x' Y := (o.w415429 hp h w457948).elim fun _ k => ⟨_, (k.2.2 _).2 rfl, fun _ => (k.2.2 _).1⟩
variable (t : w568236 H a I x x' Y)
include t
theorem w609755 : w231902 H Λ Y ∧ ∀ i j, π ∣ (Y - 1) i j := (o.w415429 hp h w457948).elim fun u k => (k.2.2 _).1 t ▸
  ⟨o.v905798 _, (o.v990159.w991579 (v662648 hp h) x u).2⟩
theorem w948337 (md' : v974137 (.span {π}) x' x'') (t' : w568236 H a I x' x'' Y') : w568236 H a I x x'' (Y' * Y) := by
  obtain ⟨u, a1, rfl, a2⟩ := o.w415429 hp h w457948
  obtain ⟨v, w747348, -, w583709⟩ := o.w415429 hp h md'
  refine ((o.v233583 hp h (u := u + v) (fun f => by simpa using add_mem (t'.1 f) (t.1 f)) fun i => ?_).2 _).2 ?_
  · rw [w747348, a1, Pi.add_apply, mul_add, add_assoc]
  · rw [(a2 _).1 t, (w583709 _).1 t', (o.v990159.w692588 o.dt v).2]
theorem w812350 (o' : w636364 p H Λ' b) {η : R' →+* R} {Γ : w427199 n R} (fl : ∀ i, w373940 H a b (a.d i) (.id R) η Γ)
    (t' : w568236 H b I (x.comp η) (x'.comp η) Y') : Y' * Γ.map x = Γ.map x' * Y := by
  obtain ⟨v, w747348, -, w583709⟩ := o'.w415429 hp h (x := x.comp η) (x' := x'.comp η) fun f => w457948 (η f)
  obtain ⟨u, -, rfl, a2⟩ := o.w415429 hp h w457948
  have := o.pad.2
  rw [(a2 _).1 t, (w583709 _).1 t']
  exact (o.v990159.v284890 o'.v990159 η (fun k => η (b.t k)) (fun i => o'.v113546 (Ideal.mem_span_singleton_self _) (a.d i))
    (fun i => by simpa [w373940, w954568, o.dt] using! fl i) w747348).2
theorem w589231 {d : w927134 A} (c : d π = 0) (l : ∀ k, ∀ z ∈ I ^ k, d z ∈ I ^ k) : w373940 H a a d x x' Y := by
  obtain ⟨u, a1, rfl, a2⟩ := o.w415429 hp h w457948
  have := h.2.2.1
  rw [w373940, (a2 _).1 t, (o.v990159.w643127 ⟨c, l⟩ (o.v113546 h.2.2.2.1 d)).2, w954568, w954568]
  simp only [a1, map_add, d.leibniz, c, smul_zero, add_zero]
  exact sub_add_cancel _ _
theorem w566846 {𝔟 : Ideal A} {k : ℕ} (l : I ^ k ≤ 𝔟) (hu : ∀ i, x' (a.t i) = x (a.t i) + π * u i)
    (s : ∀ i j, ∀ r ∈ I, r * (u i * u j) ∈ 𝔟) : (∀ f, ∃ e ∈ 𝔟, x' f = x f + π * (∑ j, u j * x (a.d j f) + e)) ∧
      ∃ e : w427199 n A, (∀ i j, e i j ∈ 𝔟) ∧ Y = 1 + π • (ad H.L A (∑ j, u j • fun r => x (a.A j r)) + e) := by
  obtain ⟨rfl, a2⟩ := o.v233583 hp h t.1 hu
  rw [(a2 _).1 t, w954568]
  exact o.v990159.w460581 (v662648 hp h) x u l fun i j K r e =>
    s i j r ((v662648 hp h).w294927 h.2.2.2.2.1 h.2.2.2.2.2.choose_spec.2.1 i j K r e)
end w636364
theorem w560396 (d : w927134 A) (k : ℕ) : ∀ z ∈ Ideal.span {(p : A)} ^ k, d z ∈ Ideal.span {(p : A)} ^ k := by
  simp only [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  rintro _ ⟨z, rfl⟩
  exact ⟨d z, by rw [← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]⟩
theorem low (h : ∀ i j, π ∣ (Y - 1) i j) (i j : Fin n) (l : H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ) : π ∣ Y i j := by
  simpa [one_apply_ne (ne_of_apply_ne (H.wt · ⬝ᵥ μ) l.ne)] using h i j

theorem v685860 : w090124 := fun _ _ H s => (v392561 s).imp fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ I π x x' h w457948 => by
  have o := w254398 ok
  refine ⟨o.w649965 hp h w457948, fun Y t => ?_⟩
  obtain ⟨w747348, w583709⟩ := o.w609755 hp h w457948 t
  have := h.2.2.1
  exact ⟨w747348, fun i j => Ideal.mem_span_singleton.2 (w583709 i j), fun e => ((g.2 p μ hp l w).2 A I this h.2.2.2.1).w988505 h.1
    (IsAdicComplete.le_jacobson_bot I h.2.2.2.1) w747348 (low (e ▸ w583709)), fun _ _ => o.w948337 hp h w457948 t⟩⟩
theorem v284890 : w670887 := fun _ _ _ _ => ⟨1, one_pos, fun _ _ _ hp _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ _ w594483 fl _ _ _ _ _ _ h w457948 t =>
  (w254398 ok).w812350 hp h w457948 t (w254398 w594483) fl⟩
theorem w251474 (h : a.v364617 p H μ Λ) (i : Fin m) : w373940 H a a (a.d i) (.id R) a.φ a.G := by
  simpa [w373940, h.dt] using h.flat i
theorem v795964 : w920562 := fun _ _ H s => (v392561 s).imp fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ φ x pa w384715 => by
  have o := w254398 ok
  have h := w206300 hp (by have := (g.2 p μ hp l w).1; omega) pa
  have w457948 := fun x : R →+* A => w411717 (x := x) w384715 ok.pad.2
  have := pa.2
  obtain ⟨Y, t, un⟩ := o.w649965 hp h (w457948 x)
  refine ⟨⟨_, ⟨Y, t, rfl⟩, fun _ ⟨Y', t', e⟩ => un Y' t' ▸ e⟩, ?_⟩
  rintro _ ⟨Y, t, rfl⟩
  obtain ⟨w747348, w583709⟩ := o.w609755 hp h (w457948 x) t
  obtain ⟨Y', c1, c2⟩ := ((g.2 p μ hp l w).2 A _ this h.2.2.2.1).w988505 h.1 (IsAdicComplete.le_jacobson_bot _ h.2.2.2.1) w747348 (low w583709)
  obtain ⟨k, w456038, w475049⟩ := ok.wn
  refine ⟨⟨_, w939312 c1 (w179757 w456038 x), by rw [w475049, Matrix.map_mul, w449680, ← mul_assoc, c2, mul_assoc]⟩, fun d => w126605
    (o.w933898 h.2.2.2.1 (w251474 ok) d) (o.w589231 hp h (w457948 x) t (d.map_natCast p) (w560396 d)), ?_⟩
  rintro x' _ Z ⟨Y₁, t₁, rfl⟩ z
  have w066881 : v974137 _ (x.comp a.φ) (x'.comp a.φ) := fun f => z.1 (a.φ f)
  obtain ⟨Y₂, t₂, -⟩ := o.w649965 hp h w066881
  have z' := w660661 φ (v011502 φ) z
  have t₃ := o.w948337 hp h w066881 t₂ (w457948 x') t₁
  rw [w697109, mul_assoc, ← o.w812350 hp h z.1 z o (w251474 ok) t₂, ← mul_assoc, ← mul_assoc,
    (o.w649965 hp h t₃.1).unique t₃ (o.w948337 hp h (w457948 x) t z'.1 z')]⟩
theorem w636364.w542260 (o : w636364 p H Λ a) (hp : p.Prime) (h : w544874 p I π) (G : w161820 H μ A) (e : Fin m ≃ {c // H.wt c ⬝ᵥ μ = -1 ∧ H.wt c ∈ Λ})
    (he : IsUnit (of fun i j => a.A i (e j).1).det) (x : R →+* A) (Z : w295602 n A) (lo : w135607 H μ Λ Z) :
    ∃! x', v974137 (Ideal.span {π}) x x' ∧ ∃ Y, w568236 H a I x x' Y ∧ w925180 H μ (Y * ex H (π • Z)) := by
  have := h.2.2.1
  have j := IsAdicComplete.le_jacobson_bot I
  have w148467 : ∀ {r}, π ∣ r → r ∈ I := fun t => I.mem_of_dvd t h.2.2.2.2.1
  have mv : ∀ (J : Ideal A) (M : w427199 n A) v i, (∀ r, M i r * v r ∈ J) → (M *ᵥ v) i ∈ J := fun J M v i t => by
    rw [mulVec, dotProduct]; exact sum_mem fun r _ => t r
  have w652651 : w135607 H μ Λ (π • Z) := fun i t => lo i (right_ne_zero_of_mul t)
  have h0 : ∀ i, G.h (e i).1 = 0 := fun i => by_contra fun t => by simpa [show H.wt _ = 0 from G.w337343 _ t] using (e i).2.1
  have w457948 : ∀ x u, v974137 (.span {π}) x (o.v990159.v685860 (v662648 hp h) x u) := fun x u f =>
    Ideal.mem_span_singleton.2 ((o.v990159.w991579 (v662648 hp h) x u).1 f)
  have k := fun x u => ((o.v233583 hp h (fun f => w148467 (Ideal.mem_span_singleton.1 (w457948 x u f))) (o.v990159.w138467 _ x u o.dt)).2 _).2 rfl
  have d : ∀ u i, π ∣ (o.v990159.Y (v662648 hp h) x u *ᵥ (G.h + π • Z) - G.h) i := fun u i => by
    rw [show o.v990159.Y (v662648 hp h) x u *ᵥ (G.h + π • Z) - G.h = (o.v990159.Y (v662648 hp h) x u - 1) *ᵥ (G.h + π • Z) + π • Z by
      rw [sub_mulVec, one_mulVec]; abel]
    refine dvd_add ?_ ⟨Z i, rfl⟩
    rw [mulVec, dotProduct]
    refine Finset.dvd_sum fun r _ => Dvd.dvd.mul_right ?_ _
    exact (o.v990159.w991579 (v662648 hp h) x u).2 i r
  choose F hF using fun u i => d u (e i).1
  simp only [Pi.sub_apply, h0, sub_zero] at hF
  have q : ∀ u, w925180 H μ (o.v990159.Y (v662648 hp h) x u * ex H (π • Z)) ↔ F u = 0 := fun u => by
    have b := w939312 (o.v905798 (x := x) (u := u) (v662648 hp h)) (G.w107602 w652651)
    have v := fun i => (congrFun ((mulVec_mulVec _ _ _).symm.trans (congrArg _ (G.w587601 w652651))) _).trans (hF u i)
    refine ⟨fun t => funext fun i => h.2.1.1 ((v i).symm.trans ?_), fun t => G.w057009 b (G.w658578 j ?_) (funext fun i => ?_)⟩
    · simpa only [v139598, mulVec_diagonal, (e i).2.1, if_true, one_mul, Pi.zero_apply, mul_zero] using congrFun (G.w767007 t) (e i).1
    · rw [Matrix.map_mul, G.w477719, show Ideal.Quotient.mk I ∘ (π • Z) = 0 from funext fun i =>
        Ideal.Quotient.eq_zero_iff_mem.2 (w148467 ⟨_, rfl⟩), show (o.v990159.Y (v662648 hp h) x u).map (Ideal.Quotient.mk I) =
          (1 : w427199 _ A).map (Ideal.Quotient.mk I) from Matrix.ext fun r c => Ideal.Quotient.eq.2
            (w148467 ((o.v990159.w991579 (v662648 hp h) x u).2 r c))]
      simp [ex, L.w611040, v879687, v747052]
    · rw [v139598, mulVec_diagonal, Pi.zero_apply]
      split_ifs with c
      · refine mul_eq_zero_of_right _ (by_contra fun z => z ?_)
        obtain ⟨r, rfl⟩ : ∃ r, (e r).1 = i := ⟨e.symm ⟨i, c, w467740.v481252 (U := Λ) b.2 G.w337343 (fun _ s _ t => by
          rwa [Set.mem_singleton_iff.1 t, add_zero]) i z⟩, by simp⟩
        rw [v, t, Pi.zero_apply, mul_zero]
      · exact zero_mul _
  obtain ⟨u, u1, w780697⟩ := w053241 (I := I) F (L := ((of fun i j => a.A i (e j).1).map x)ᵀ)
    (by rw [det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact he.map x) fun N u z t i => by
      obtain ⟨-, E, e1, e2⟩ := o.w566846 hp h (w457948 _ z) (k (o.v990159.v685860 (v662648 hp h) x u) z) (𝔟 := I ^ (N + 1)) le_rfl
        (o.v990159.w138467 _ _ z o.dt) fun i j r s => by
          rw [pow_succ']; exact Ideal.mul_mem_mul s (Ideal.mul_mem_right _ _ (t i))
      have := hF (u + z) i
      rw [(o.v990159.w692588 o.dt z).2, ← mulVec_mulVec, e2, add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, hF, Pi.smul_apply,
        smul_eq_mul, ← mul_add] at this
      rw [Pi.sub_apply, Pi.sub_apply, ← h.2.1.1 this, add_sub_cancel_left, add_mulVec, Pi.add_apply, add_sub_right_comm,
        w954568, sum_mulVec, Finset.sum_apply, show (((of fun i j => a.A i (e j).1).map x)ᵀ *ᵥ z) i = ∑ r, x (a.A r (e i).1) * z r from rfl,
        ← Finset.sum_sub_distrib]
      refine add_mem (sum_mem fun r _ => ?_) (mv _ _ _ _ fun r => Ideal.mul_mem_right _ _ (e1 _ r))
      rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_comm _ (z r), ← mul_sub, pow_succ]
      refine Ideal.mul_mem_mul (t r) ?_
      rw [← w600122, eq_add_of_sub_eq (rfl : o.v990159.Y (v662648 hp h) x u *ᵥ (G.h + π • Z) - G.h = _), mulVec_add, L.w605519 _ G.h,
        G.w371642, w601201, Pi.add_apply, Pi.neg_apply, mulVec_diagonal, (e i).2.1, add_sub_assoc]
      exact add_mem (mv _ _ _ _ fun s => I.mul_mem_left _ (w148467 (d u s)))
        (by simpa using w148467 (Ideal.mem_span_singleton.1 (w457948 x u (a.A r (e i).1))))
  refine ⟨_, ⟨w457948 x u, _, k x u, (q u).2 u1⟩, fun x' ⟨w747348, Y, w583709, w462446⟩ => ?_⟩
  obtain ⟨v, -, rfl, w810668⟩ := o.w415429 hp h w747348
  rw [w780697 v ((q v).1 ((w810668 _).1 w583709 ▸ w462446))]
theorem w656176 : w366161 := fun _ _ H s => (v392561 s).imp fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ I π x h =>
  have := h.2.2.1
  have G := (g.2 p μ hp l w).2 A I this h.2.2.2.1
  ⟨ok.w076561.elim fun e he => (w254398 ok).w542260 hp h G e he x, fun _ => G.w100519 h.2.1 (IsAdicComplete.le_jacobson_bot I h.2.2.2.2.1)⟩⟩

end w581521.w568236
