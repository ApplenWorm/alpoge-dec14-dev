import P.M81000
import P.M23170

set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w960598
open Matrix w380013 w380013.w559729 w579530
open Ideal (mem_span_singleton mem_span_singleton_self)
open Ideal.Quotient (mk)
variable {p : ℕ} {R S A B W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] {m : ℕ} {U V T : w798693 p W m}
  {β : A →+* B}

theorem w124419 (s : v795985 p β) (q : (w584435 p B).IsPrime) : (w584435 p A).IsPrime :=
  (le_antisymm (fun a h => mem_span_singleton.2 (s a (mem_span_singleton.1 h))) (w581521.w568236.v011502 β) : (w584435 p B).comap β = w584435 p A) ▸ q.comap β
theorem w518440 (el : w760503) (hp : p.Prime) {η : R →+* S} (k : w590302 p S) (w368920 : w377851 p η) (s : v795985 p β) (a : IsAdicComplete (w584435 p A) A)
    (b : IsAdicComplete (w584435 p B) B) {x : R →+* A} {F : S →+* B} (e : F.comp η = β.comp x)
    (h : ∀ v, ∃ u, mk (w584435 p B) (F v) = mk _ (β u)) : ∃ f : S →+* A, f.comp η = x ∧ β.comp f = F := by
  obtain ⟨g, hg⟩ := v236714 s ((mk _).comp F) h
  have i : Function.Injective (w693447 (p := p) β) :=
    Ideal.quotientMap_injective' fun a h => mem_span_singleton.2 (s a (mem_span_singleton.1 h))
  obtain ⟨f, ⟨rfl, f2⟩, -⟩ := el p R S A η hp k w368920 _ a (mem_span_singleton_self _) x g
    (RingHom.ext fun r => i ((DFunLike.congr_fun hg _).trans (congrArg (mk _) (DFunLike.congr_fun e r))))
  exact ⟨f, f2, (el p R S B η hp k w368920 _ b (mem_span_singleton_self _) (β.comp x) ((mk _).comp F) (congrArg (mk _).comp e)).unique
    ⟨RingHom.ext (DFunLike.congr_fun hg), congrArg β.comp f2⟩ ⟨rfl, e⟩⟩
theorem w033987 {τ π l} (a : w954675 U T τ) (b : w954675 U V π) (e : RingHom.comp l τ = π) : w954675 T V l :=
  ⟨(a.w403562 l).symm.trans (e ▸ b.1), fun i => by rw [← a.2, ← b.2, ← e]; rfl⟩
theorem w058720 {π : U.S →+* V.S} {z s u} (k : u ∈ s) : w353565 π z s → w353565 π z {u} := fun ⟨B, Q, _, _, θ, r, β, F, a, b, c, d, h⟩ =>
  ⟨B, Q, _, _, θ, r, β, F, a, b, c, d, fun _ e => e ▸ h u k⟩
theorem v874003 {n : ℕ} {x x' : R →+* A} {u u' : Fin n → R} (h : (p : R) ∣ ∑ l, u l * u' l - 1) (d : ∀ r, (p : A) ∣ x r - x' r) :
    (p : A) ∣ ∑ l, x (u l) * x' (u' l) - 1 := by
  convert dvd_sub (w669836 x h) (Finset.dvd_sum (s := Finset.univ) fun l _ => (d (u' l)).mul_left (x (u l))) using 1
  simp only [map_sub, map_sum, map_mul, map_one, mul_sub, Finset.sum_sub_distrib]
  ring
theorem w511153 (w : w371044 p W) (el : w760503) (ex : w870515) (w910061 : w748115) (e1 : w842124) (w694113 : w258687) (w430807 : w703814) {π} (a : w954675 U V π) (d : U.w806956) (y : R →+* V.S)
    {ι : Type} [Fintype ι] (c : ι → R) {C : Subring (R ⧸ w584435 p R)} (w368920 : C.subtype.Etale)
    (le : C ≤ .closure (Set.range fun i => mk _ (c i))) (s : v795985 p β) (w032096 : IsAdicComplete (w584435 p A) A)
    (w246440 : IsAdicComplete (w584435 p B) B) [Nontrivial B] (q : (w584435 p A).IsPrime) {f : U.S →+* A} {F : V.S →+* B} (e : F.comp π = β.comp f)
    (h : ∀ r, ∃ u, (p : B) ∣ F (y r) - β u) (k : ∀ i, ∃ t r, IsUnit (f t) ∧ (p : V.S) ∣ π t * y (c i) - π r) :
    ∃ (U' V' : w798693 p W m) (τ : U.S →+* U'.S) (ρ : V.S →+* V'.S) (ω : U'.S →+* V'.S) (f' : U'.S →+* A), w954675 U U' τ ∧ w954675 V V' ρ ∧
      w954675 U' V' ω ∧ U'.w806956 ∧ Nontrivial V'.S ∧ ρ.comp π = ω.comp τ ∧ f'.comp τ = f ∧ ∀ r, ∃ v, (p : V'.S) ∣ ρ (y r) - ω v := by
  choose t r t1 t2 using k
  have w753228 : IsUnit (f (∏ i, t i)) := by rw [map_prod]; exact IsUnit.prod_univ_iff.2 t1
  obtain ⟨U₁, π₁, a1, d1, u1, x1⟩ := v807956 w e1 (∏ i, t i) d (fun n => q.ne_top (Ideal.eq_top_of_isUnit_mem _ (w581521.w568236.v011502 f n) w753228))
    (mem_span_singleton_self _) fun _ n => (mem_span_singleton.1 n).mul_left _
  obtain ⟨f₁, rfl⟩ := x1 A f w032096 w753228
  obtain ⟨V₁, ρ₁, ω₁, w747348, w583709, w462446, w838305⟩ := w938532 w w910061 w694113 a a1
  obtain ⟨F₁, rfl, c1⟩ := w838305 B F (β.comp f₁) w246440 e.symm
  have j : ∀ x, ω₁ (π₁ x) = ρ₁ (π x) := DFunLike.congr_fun w462446
  obtain ⟨T, τ, l, g1, g2, w731638, w969539⟩ := w620623 w ex el w583709 (((w430807 p W m U₁ w).2 V₁ ω₁ w583709).2.2.1 d1 F₁.domain_nontrivial).1 C w368920
    (w693447 (ρ₁.comp y)) fun v n => ((Subring.closure_le (t := ((mk _).comp ω₁).range.comap (w693447 (ρ₁.comp y)))).2 (by
      rintro _ ⟨i, rfl⟩
      obtain ⟨o, ho⟩ := (isUnit_of_dvd_unit (map_dvd π₁ (Finset.dvd_prod_of_mem t (Finset.mem_univ i))) u1).exists_left_inv
      have := (w669836 ρ₁ (t2 i)).mul_left (ω₁ o)
      rw [map_sub, map_mul, ← j, ← j, mul_sub, ← mul_assoc, ← map_mul, ho, map_one, one_mul, ← map_mul] at this
      exact ⟨_, (w875217.2 this).symm⟩) (le n)).imp fun _ => Eq.symm
  obtain ⟨f₂, rfl, w816711⟩ := w518440 el w.1 T.pad ((w694113 p W m U₁ w).1 T τ g1) s w032096 w246440 (x := f₁) (F := F₁.comp l)
    (by rw [RingHom.comp_assoc, g2, c1]) fun v => (w969539 (((mk _).comp β).range.comap (w693447 F₁))
      (fun u => ⟨f₁ u, congrArg (mk _) (DFunLike.congr_fun c1 u).symm⟩) (fun u => by
        obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
        exact (h u).imp fun _ n => (w875217.2 n).symm) v).imp fun _ => Eq.symm
  obtain ⟨U₂, π₂, f₃, w674330, w399631, rfl⟩ := v387518 w e1 w032096 q f₂
  obtain ⟨V₂, ρ₂, ω, w630743, w367541, w030712, w862646⟩ := w938532 w w910061 w694113 (w033987 g1 w583709 g2) w674330
  obtain ⟨F₂, -⟩ := w862646 B F₁ (β.comp f₃) w246440 w816711
  have j' : ∀ x, ω (π₂ x) = ρ₂ (l x) := DFunLike.congr_fun w030712
  exact ⟨U₂, V₂, π₂.comp (τ.comp π₁), ρ₂.comp ρ₁, ω, f₃, (a1.comp g1).comp w674330, w747348.comp w630743, w367541, w399631, F₂.domain_nontrivial,
    RingHom.ext fun u => ((j' _).trans (congrArg ρ₂ ((DFunLike.congr_fun g2 _).trans (j u)))).symm, rfl,
    fun u => (w731638 (mk _ u)).elim fun v n => ⟨π₂ v, by rw [j']; exact map_sub ρ₂ _ _ ▸ w669836 ρ₂ (w875217.1 n)⟩⟩
theorem w421428 [Algebra A B] (i : Function.Injective (algebraMap A B)) {Z : Subring A} {x : R →+* A} (h : ∀ r, x r ∈ Z) {u : A}
    (k : IsAlgebraic ((algebraMap A B).comp x).range (algebraMap A B u)) : IsAlgebraic Z u := by
  obtain ⟨θ, e⟩ := w055653 (algebraMap Z B) (i.comp Subtype.val_injective) ((algebraMap A B).comp x).range.subtype
    (by rintro ⟨_, r, rfl⟩; exact ⟨⟨_, h r⟩, rfl⟩)
  exact (isAlgebraic_algebraMap_iff i).1 (k.ringHom_of_comp_eq θ (RingHom.id B) (.of_comp (f := algebraMap Z B) (by
    rw [← RingHom.coe_comp, e]; exact Subtype.val_injective)) e)
theorem w517209 [IsDomain B] {n : ℕ} {Z : Subring B} (h : ∀ a, β a ∈ Z) {g : w427199 n B} {k : w427199 n A} (d : β k.det ≠ 0)
    (a : ∀ i j, IsAlgebraic Z ((g * k.map β) i j)) (i j) : IsAlgebraic Z (g i j) := by
  have u : ∀ a, IsAlgebraic Z (β a) := fun a => isAlgebraic_algebraMap (⟨_, h a⟩ : Z)
  refine .of_mul (mem_nonZeroDivisors_of_ne_zero d) (u _) ?_
  rw [show β k.det * g i j = (g * k.map β * k.adjugate.map β) i j by
    rw [mul_assoc, show k.adjugate.map β = (k.map β).adjugate from β.map_adjugate k, mul_adjugate, mul_smul_comm, mul_one, β.map_det]
    rfl, Matrix.mul_apply]
  exact sum_mem (S := Subalgebra.algebraicClosure Z B) fun l _ => (a i l).mul (u _)
theorem w733844 {n l : ℕ} {H : w692049.w555103 n l} {μ} {g : w427199 n A} (h : ∀ i j, g i j ≠ 0 → H.wt i - H.wt j ∈ w476069.w095070 ⊤ μ) : w925180 H μ g :=
  fun i j c => by_contra fun z => c.ne (sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (h i j z).2))
def w386976 : Prop := w280016 fun p _ _ H μ _ _ => ∀ (A : Type) [CommRing A], w590302 p A → w380013.w559729.w161820 H μ A ∧ ∀ (σ : A →+* A) N, ∀ x ∈ v885827 p H μ σ N,
  w925180 H μ x ∧ ∀ (B : Type) [CommRing B] (j : A →+* B), IsRegular (p : B) → IsRegular (x.map j).det
theorem v642264 : w386976 := fun _ _ H s => (v392561 s).imp fun c g => ⟨g.1, fun _ p μ hp l w A _ pa => by
  have G := (g.2 p μ hp l w).2 A _ pa.2 (mem_span_singleton_self _)
  have γ : w476069.w161820 H A := ⟨isUnit_of_mul_isUnit_left (y := 3) (by norm_num; exact G.w042391),
    isUnit_of_mul_isUnit_left (y := 2) (by norm_num; exact G.w042391), G.k, fun i hi => by
      have := congrArg (Int.castRingHom A).mapMatrix (s.w778835 i hi)
      rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from w476069.w689330 i] at this
      rw [w476069.w689330]; exact this⟩
  refine ⟨G, ?_⟩
  rintro σ N _ ⟨ν, k, ⟨h, -⟩, -, rfl⟩
  refine ⟨w318516 (w885129 _) (w733844 fun i j => not_imp_comm.1 ((γ.w484050 h).2 i j)), fun B _ j r => ?_⟩
  rw [Matrix.map_mul, det_mul, w906207, w225860, det_diagonal, Finset.prod_pow_eq_pow_sum]
  exact (r.pow _).mul (w141970 ((γ.w667625 h).1.map j.mapMatrix)).isRegular⟩

end w581521.w556393.w960598
