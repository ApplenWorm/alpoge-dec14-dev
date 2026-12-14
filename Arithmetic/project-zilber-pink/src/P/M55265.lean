import P.M29731
import P.M21189
set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w442963
open MvPowerSeries w380013 w380013.w442963
open Ideal (span mem_span_singleton)

variable {p m : ℕ} {R S T R' S' W : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing R'] [CommRing S'] [CommRing W]

variable (p) in
def w583508 (q : R →+* R') : Prop := Function.Surjective q ∧ ∀ x, q x = 0 ↔ (p : R) ∣ x
variable (p R) in
abbrev w246276 : R →+* R ⧸ w584435 p R := Ideal.Quotient.mk _
theorem w522315 : w583508 p (w246276 p R) := ⟨Ideal.Quotient.mk_surjective, fun _ => Ideal.Quotient.eq_zero_iff_mem.trans mem_span_singleton⟩
theorem w583508.v048702 {q : R →+* R'} (h : w583508 p q) : ∃ e : (R ⧸ w584435 p R) ≃+* R', ∀ x, e (w246276 p R x) = q x :=
  ⟨(Ideal.quotEquivOfEq (Ideal.ext fun x => mem_span_singleton.trans (h.2 x).symm)).trans
    (RingHom.quotientKerEquivOfSurjective h.1), fun _ => rfl⟩
theorem w583508.eq {q : R →+* R'} (h : w583508 p q) {a b : R} : q a = q b ↔ (p : R) ∣ a - b := by rw [← h.2, map_sub, sub_eq_zero]
theorem w583508.v665726 {q : R →+* R'} (h : w583508 p q) : (p : R') = 0 := by rw [← map_natCast q, h.2]
theorem w583508.v236714 {q : R →+* R'} (h : w583508 p q) (g : R →+* T) (h0 : (p : T) = 0) : ∃ g' : R' →+* T, g'.comp q = g :=
  ⟨_, q.liftOfSurjective_comp h.1 ⟨g, fun x hx => by
    obtain ⟨y, rfl⟩ := (h.2 x).1 hx
    rw [RingHom.mem_ker, map_mul, map_natCast, h0, zero_mul]⟩⟩
theorem w583508.w488423 {q : R →+* R'} (h : w583508 p q) : w583508 p (MvPowerSeries.map (σ := Fin m) q) := by
  refine ⟨fun f => ?_, fun f => by simp only [w898334, MvPowerSeries.ext_iff, coeff_map, map_zero, h.2]⟩
  choose u hu using fun d => h.1 (coeff d f)
  obtain ⟨g, hg⟩ := w997554 u
  exact ⟨g, MvPowerSeries.ext fun d => by rw [coeff_map, hg, hu]⟩
theorem w583508.w455305 {σ : Type} {q : R →+* R'} (h : w583508 p q) : w583508 p (MvPolynomial.map (σ := σ) q) :=
  ⟨MvPolynomial.map_surjective q h.1, fun f => by
    simp only [← map_natCast (MvPolynomial.C : R →+* MvPolynomial σ R), MvPolynomial.C_dvd_iff_dvd_coeff, MvPolynomial.ext_iff,
      MvPolynomial.coeff_map, ← h.2]
    rfl⟩
theorem w309792 {q : R →+* R'} {q' : S →+* S'} (h : w583508 p q) (h' : w583508 p q') {η : R →+* S} :
    w377851 p η ↔ ∃ f : R' →+* S', f.Etale ∧ f.comp q = q'.comp η := by
  obtain ⟨e, he⟩ := h.v048702
  obtain ⟨e', w681963⟩ := h'.v048702
  have c := @RingHom.Etale.stableUnderComposition
  constructor <;> rintro ⟨f, a, b⟩
  · refine ⟨_, c _ e'.toRingHom (c e.symm.toRingHom f (.of_bijective e.symm.bijective) a) (.of_bijective e'.bijective),
      RingHom.ext fun x => ?_⟩
    show e' (f (e.symm (q x))) = q' (η x)
    rw [← he, e.symm_apply_apply, ← w681963]; exact congrArg e' (RingHom.congr_fun b x)
  · refine ⟨_, c _ e'.symm.toRingHom (c e.toRingHom f (.of_bijective e.bijective) a) (.of_bijective e'.symm.bijective),
      RingHom.ext fun x => ?_⟩
    show e'.symm (f (e (w246276 p R x))) = w246276 p S (η x)
    rw [he, RingEquiv.symm_apply_eq, w681963]; exact RingHom.congr_fun b x
theorem w972601 {η : R →+* S} {ζ : S →+* T} (a : w377851 p η) (b : w377851 p ζ) : w377851 p (ζ.comp η) :=
  let ⟨f, a, a'⟩ := a
  let ⟨g, b, b'⟩ := b
  ⟨g.comp f, RingHom.Etale.stableUnderComposition f g a b, by rw [RingHom.comp_assoc, a', ← RingHom.comp_assoc, b']; rfl⟩
theorem w083187 (el : w760503) (hp : p.Prime) {η : R →+* S} (a : w590302 p S) (b : w377851 p η) (c : IsAdicComplete (w584435 p T) T) {ρ : T →+* R'}
    (h : w583508 p ρ) (x : R →+* T) (y : S →+* R') (e : y.comp η = ρ.comp x) : ∃ y' : S →+* T, ρ.comp y' = y ∧ y'.comp η = x := by
  obtain ⟨u, hu⟩ := h.v048702
  obtain ⟨y', ⟨h1, h2⟩, -⟩ := el p R S T η hp a b _ c (Ideal.mem_span_singleton_self _) x (u.symm.toRingHom.comp y)
    (RingHom.ext fun r => u.symm_apply_eq.2 ((RingHom.congr_fun e r).trans (hu _).symm))
  exact ⟨y', RingHom.ext fun s => (hu _).symm.trans (u.eq_symm_apply.1 (RingHom.congr_fun h1 s)), h2⟩

theorem w442892 {k : ℕ} {x : R} : x ∈ w584435 p R ^ k ↔ (p : R) ^ k ∣ x := by rw [Ideal.span_singleton_pow, mem_span_singleton]
theorem w058604 {I : Ideal R} (h1 : ∀ x, (∀ k, x ∈ I ^ k) → x = 0)
    (h2 : ∀ f : ℕ → R, (∀ {m n}, m ≤ n → f m - f n ∈ I ^ m) → ∃ L, ∀ n, f n - L ∈ I ^ n) : IsAdicComplete I R where
  haus' x hx := h1 x (by simpa only [SModEq.zero, smul_eq_mul, Ideal.mul_top] using hx)
  prec' f hf := by
    simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hf ⊢
    exact h2 f hf
theorem w309934 {i : ℕ} (h : (p : R) ^ i = 0) : IsAdicComplete (w584435 p R) R :=
  w058604 (fun x hx => by simpa [w442892, h] using hx i) fun f hf => ⟨f i, fun n => by
    rcases le_total n i with e | e
    · exact hf e
    · have := hf e
      rw [w442892, h, zero_dvd_iff, sub_eq_zero] at this
      simp [this]⟩
theorem w841299 (h : IsAdicComplete (w584435 p R) R) {x y : R} (u : IsUnit x) (d : (p : R) ∣ x - y) : IsUnit y := by
  obtain ⟨v, w573381⟩ := u.exists_right_inv
  have := Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot (w584435 p R) (mem_span_singleton.2 d)) (-v)
  exact isUnit_of_mul_isUnit_left (y := v) (by convert this using 1; linear_combination w573381)
theorem w701490 {π : R} {x : R} (h : ∃ n, ¬ π ^ n ∣ x) : ∃ a y, x = π ^ a * y ∧ ¬ π ∣ y := by
  obtain ⟨a, h1, h2⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun n => ¬ π ^ n ∣ x) (by simp) h
  obtain ⟨y, rfl⟩ := not_not.1 h1
  exact ⟨a, y, rfl, fun e => h2 (by rw [pow_succ]; exact mul_dvd_mul_left _ e)⟩
theorem w837645 (h : w590302 p R) {x : R} (x0 : x ≠ 0) : ∃ n, ¬ (p : R) ^ n ∣ x :=
  not_forall.1 fun e => x0 (v750018 h.2 fun k => w442892.2 (e k))
theorem w098751 (d : (w584435 p R).IsPrime) {a b : R} (ha : ¬ (p : R) ∣ a) (hb : ¬ (p : R) ∣ b) : ¬ (p : R) ∣ a * b := fun e =>
  (d.mem_or_mem (mem_span_singleton.2 e)).elim (fun h => ha (mem_span_singleton.1 h)) fun h => hb (mem_span_singleton.1 h)
theorem w780076 (d : (w584435 p R).IsPrime) : ¬ (p : R) ∣ 1 := fun e => d.ne_top ((Ideal.eq_top_iff_one _).2 (mem_span_singleton.2 e))
theorem v202846 (h : w590302 p R) (d : (w584435 p R).IsPrime) : IsDomain R := by
  haveI : Nontrivial R := nontrivial_of_ne 1 0 fun e => w780076 d (e ▸ dvd_zero _)
  haveI : NoZeroDivisors R := ⟨fun {a b} e => by
    by_contra! z
    obtain ⟨i, a, rfl, ha⟩ := w701490 (w837645 h z.1)
    obtain ⟨j, b, rfl, hb⟩ := w701490 (w837645 h z.2)
    rw [mul_mul_mul_comm, ← pow_add, (h.1.pow _).left.mul_left_eq_zero_iff] at e
    exact w098751 d ha hb (e ▸ dvd_zero _)⟩
  exact NoZeroDivisors.to_isDomain R
theorem w414361 {β : R →+* S} (s : v795985 p β) (r : IsRegular (p : S)) (k : ℕ) {a : R} (h : (p : S) ^ k ∣ β a) : (p : R) ^ k ∣ a := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    obtain ⟨a, rfl⟩ := s a ((dvd_pow_self _ k.succ_ne_zero).trans h)
    rw [map_mul, map_natCast, pow_succ', r.left.dvd_cancel_left] at h
    rw [pow_succ']; exact mul_dvd_mul_left _ (ih h)
theorem v163401 (w : w371044 p W) : ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (_ : CharP k p) (q : W →+* k), w583508 p q := by
  haveI := w.2.2.1
  letI := Ideal.Quotient.field (w584435 p W)
  refine ⟨W ⧸ w584435 p W, inferInstance, .of_exists_root _ fun f hf i => ?_, (CharP.charP_iff_prime_eq_zero w.1).2 w522315.v665726, _, w522315⟩
  obtain ⟨g, rfl, e, hg⟩ := Polynomial.lifts_and_degree_eq_and_monic
    (Polynomial.map_surjective (w246276 p W) Ideal.Quotient.mk_surjective f) hf
  obtain ⟨a, ha⟩ := w.2.2.2 g hg (e ▸ Polynomial.degree_pos_of_irreducible i)
  exact ⟨w246276 p W a, by rw [Polynomial.eval_map, Polynomial.eval₂_hom, w522315.2]; exact ha⟩
theorem w539127 (w : w371044 p W) {a : W} (h : ¬ (p : W) ∣ a) : IsUnit a := by
  obtain ⟨b, c, hc, e⟩ := w.2.2.1.exists_inv (mt mem_span_singleton.1 h)
  exact isUnit_of_mul_isUnit_right (w841299 w.2.1.2 isUnit_one (by rw [← e, add_sub_cancel_left]; exact mem_span_singleton.1 hc))

def ext (U : w798693 p W m) (i : U.S →+* T) (a : w590302 p T) (b : w377851 p i) : w798693 p W m :=
  ⟨T, i.comp U.j, fun l => i (U.t l), a, by rw [← MvPolynomial.comp_eval₂Hom]; exact w972601 U.w368920 b⟩
def v361912 {ι : Type} [Finite ι] (V : ι → w798693 p W m) : w798693 p W m := ⟨∀ i, (V i).S, RingHom.pi fun i => (V i).j, fun l i => (V i).t l,
  ⟨(Commute.isRegular_iff (Commute.all _)).2 fun _ _ e => funext fun i => (V i).pad.1.left (congrFun e i),
    w058604 (fun x hx => funext fun i => v750018 (V i).pad.2 fun k => w442892.2 (pi_dvd_iff.1 (w442892.1 (hx k)) i)) fun f hf => by
      choose L hL using fun i => prec' (V i).pad.2 (fun n => f n i) fun e => w442892.2 (pi_dvd_iff.1 (w442892.1 (hf e)) i)
      exact ⟨L, fun n => w442892.2 (pi_dvd_iff.2 fun i => w442892.1 (hL i n))⟩⟩, by
  choose f a b using fun i => (V i).w368920
  refine (w309792 w522315 (q' := RingHom.pi fun i => (w246276 p (V i).S).comp (Pi.evalRingHom _ i)) ⟨fun x => ?_, fun x => ?_⟩).2
    ⟨RingHom.pi f, ?_, RingHom.ext fun x => funext fun i => (RingHom.congr_fun (b i) x).trans (congrArg (w246276 p _) ?_)⟩
  · choose y hy using fun i => Ideal.Quotient.mk_surjective (x i)
    exact ⟨y, funext hy⟩
  · exact funext_iff.trans ((forall_congr' fun i => w522315.2 (x i)).trans pi_dvd_iff.symm)
  · letI := fun i => (f i).toAlgebra
    haveI := fun i => (a i).toAlgebra
    exact RingHom.etale_algebraMap.2 (inferInstance : Algebra.Etale (MvPolynomial (Fin m) W ⧸ w584435 p _) (∀ i, (V i).S ⧸ w584435 p _))
  · exact (MvPolynomial.map_eval₂Hom (RingHom.pi fun i => (V i).j) (fun l i => (V i).t l) (Pi.evalRingHom (fun i => (V i).S) i) x).symm⟩
theorem w927557 {U V V' : w798693 p W m} {π π'} (a : w954675 U V π) (b : w954675 V V' π') : w954675 U V' (π'.comp π) :=
  ⟨by rw [RingHom.comp_assoc, a.1, b.1], fun i => by rw [RingHom.comp_apply, a.2, b.2]⟩

end w581521.w556393.w442963
