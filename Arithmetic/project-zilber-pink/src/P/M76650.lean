import P.M34195
import P.M35742
import P.M08780
set_option autoImplicit false
noncomputable section
namespace w581521.w167885.w544509
open Matrix MvPolynomial NumberField w581521.w933418 Subring w128585
section
variable {F : Type} [Field F] {S T Q : Subring F} {a : F} (δ : Derivation ℤ F F)
def v568754 (Q : Subring F) : Subring F where
  carrier := {a | a ∈ Q ∧ δ a ∈ Q}
  mul_mem' := fun ⟨a, b⟩ ⟨c, d⟩ => ⟨mul_mem a c, by rw [δ.leibniz]; exact add_mem (mul_mem a d) (mul_mem c b)⟩
  one_mem' := ⟨one_mem _, by simp⟩
  add_mem' := fun ⟨a, b⟩ ⟨c, d⟩ => ⟨add_mem a c, by rw [map_add]; exact add_mem b d⟩
  zero_mem' := ⟨zero_mem _, by simp⟩
  neg_mem' := fun ⟨a, b⟩ => ⟨neg_mem a, by rw [map_neg]; exact neg_mem b⟩
def w943703 : Subfield F where
  carrier := {a | δ a = 0}
  mul_mem' := fun (a : δ _ = 0) (b : δ _ = 0) => by simp [a, b]
  one_mem' := δ.map_one_eq_zero
  add_mem' := fun (a : δ _ = 0) (b : δ _ = 0) => by simp [a, b]
  zero_mem' := map_zero δ
  neg_mem' := fun (a : δ _ = 0) => by simp [a]
  inv_mem' := fun _ (a : δ _ = 0) => (δ.leibniz_inv _).trans (by rw [a, smul_zero])
def w853000 (e : F ≃+* F) : Derivation ℤ F F := .mk' (AddMonoidHom.toIntLinearMap (.mk' (fun a => e (δ (e.symm a))) (by simp)))
  fun a b => show e (δ (e.symm _)) = a * e (δ (e.symm b)) + b * e (δ (e.symm a)) by simp
variable {δ}
theorem w645033 (h : a ∈ v568754 δ Q) (i : a⁻¹ ∈ Q) : a⁻¹ ∈ v568754 δ Q :=
  ⟨i, by rw [δ.leibniz_inv]; exact mul_mem (neg_mem (pow_mem i 2)) h.2⟩
theorem w810170 (l : S ≤ T) (e : (inclusion l).Etale) (h : ∀ s ∈ S, δ s ∈ T) (m : a ∈ T) : δ a ∈ T := by
  letI := (inclusion l).toAlgebra
  haveI : Algebra.Etale S T := RingHom.etale_algebraMap.1 e
  haveI : IsScalarTower S T F := .of_algebraMap_eq fun _ => rfl
  let d : Derivation S T (F ⧸ (1 : Submodule T F)) := .mk' ⟨⟨fun a => Submodule.Quotient.mk (δ a),
    fun a b => congrArg Submodule.Quotient.mk (δ.map_add a b)⟩, fun c x => (Submodule.Quotient.eq _).2
      (Submodule.mem_one.2 ⟨x * ⟨_, h c c.2⟩, eq_sub_of_add_eq' (δ.leibniz c x).symm⟩)⟩
    fun a b => congrArg Submodule.Quotient.mk (δ.leibniz a b)
  obtain ⟨b, k⟩ := Submodule.mem_one.1 ((Submodule.Quotient.mk_eq_zero _).1 ((d.liftKaehlerDifferential_comp_D ⟨a, m⟩).symm.trans
    (by rw [Subsingleton.elim (KaehlerDifferential.D S T _) 0, map_zero])))
  exact (show b.1 = δ a from k) ▸ b.2
variable [CharZero F]
theorem w520962 (l : S ≤ (w943703 δ).toSubring) (i : IsIntegral S a) : a ∈ w943703 δ := by
  replace i : IsIntegral (w943703 δ) a := w079515 l i
  let d : Derivation (w943703 δ) F F := .mk' ⟨δ.toLinearMap.toAddHom, fun c x => (δ.leibniz c.1 x).trans (by
    rw [show δ c.1 = 0 from c.2, smul_zero, add_zero]; rfl)⟩ δ.leibniz
  have := d.map_aeval (minpoly (w943703 δ) a) a
  rw [minpoly.aeval, map_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left ((minpoly.irreducible i).separable.aeval_derivative_ne_zero (minpoly.aeval _ _))
theorem w897780 [Algebra w340002 F] {O} : w220534 F O ≤ (w943703 δ).toSubring := w647731 fun c _ => w520962 le_rfl
  (((algebraicClosure.isAlgebraic ℚ ℂ).1 c).isIntegral.map_of_comp_eq (Rat.castHom (w943703 δ)) (algebraMap w340002 F) (RingHom.ext_rat _ _))
end
variable {D : w063846} {C : D.v410370} {s : v088177} {K : w559729} {W : w128585 D C s K} {a : W.F} {S : Subring W.F} {O : Subring ℂ} {M d : ℕ}
  {α β : w427199 D.n ℚ} {j j' : Fin W.n} {l N : ℕ} {H : w692049.w555103 s.N l} {b : Fin s.m} {δ : Derivation ℤ W.F W.F}
theorem w208822 (a : 𝓞 K) : W.κ a ∈ W.w473227 S := a.isIntegral.map_of_comp_eq (Int.castRingHom S) W.κ (RingHom.ext_int _ _)
theorem w044465 : ∀ a ∈ S ⊔ w220534 W.F O, W.π α a ∈ W.pS α S ⊔ w220534 W.F O :=
  sup_le (c := comap (W.π α : W.F →+* W.F) (W.pS α S ⊔ w220534 W.F O))
    (fun a m => (le_sup_left : _ ≤ W.pS α S ⊔ w220534 W.F O) (w261893.2 ⟨a, m, rfl⟩))
    (w647731 fun c m => (le_sup_right : _ ≤ W.pS α S ⊔ w220534 W.F O) (w411931.2 ⟨c, m, ((W.π α).commutes c).symm⟩))
variable (W j j' α O d) in
abbrev Qq : Subring W.F := W.v080436 (3 * d ^ 2) ⊓ W.w473227 (W.S j ⊔ W.pS α (W.S j') ⊔ w220534 W.F O)
variable (W j j' α) in
def w473444 : w427199 s.m W.F := of fun i c => W.π α (W.d j' c ((W.π α).symm ((W.P j).t i)))
variable (A : W.w706838 H N)
include A
theorem w555267 (m : 3 ∣ M) : W.S j ⊔ W.B O M (W.i j) = W.v080436 M ⊓ W.w473227 (W.S j ⊔ w220534 W.F O) := by
  refine le_antisymm (sup_le (le_inf (A.w936024 m) (le_sup_left.trans w708049)) (inf_le_inf_left _ (w768119 A.w112907))) fun a u => ?_
  have h1 : W.h (W.i j) j 1 ∈ W.w473227 (W.Z O (W.i j)) := v132512 w208822 (fun l => w708049 (w706542 l)) _
  have n0 : (N : W.F) ≠ 0 := Nat.cast_ne_zero.2 A.fin.2.2.1.ne'
  have h0 := (A.gen j).2.1
  have g1 := mul_mem (natCast_mem _ N) h1
  have g2 := A.w936024 m (mul_mem (natCast_mem _ N) (A.w612190 (j := j) j))
  obtain ⟨n, k⟩ := w137668 g1 (sup_le (A.w842204.2 ⟨⟨fun a => w151181 _ (w208822 a), fun l => w151181 _ (w708049 (w706542 l))⟩,
    ⟨1, by rwa [pow_one, mul_right_comm, mul_inv_cancel₀ n0, one_mul]⟩, ⟨1, by
      rw [pow_one, mul_inv_cancel_right₀ h0]; exact natCast_mem _ N⟩⟩) ((le_sup_left.trans w708049).trans (w151181 _))) u.2
  exact w141192 (S := W.B O M (W.i j)) ⟨g2, g1⟩ (mul_ne_zero n0 h0) le_sup_right (le_sup_left (a := W.S j) (by
    rw [mul_inv]; exact mul_mem (A.w842204.1 le_rfl).2.1 (A.w842204.1 le_rfl).2.2)) ⟨n, mul_mem (pow_mem g2 n) u.1, k⟩
theorem w750049 (m : a ∈ W.S j) : W.d j b a ∈ W.S j := (A.w368920 j).2.2.2.1 b ⟨a, m⟩ ▸ ((W.P j).d b ⟨a, m⟩).2
theorem w006465 (e : W.w862183 O M) (m : a ∈ W.S j ⊔ W.B O M (W.i j)) : W.d j b a ∈ W.S j ⊔ W.B O M (W.i j) :=
  let ⟨l, e, _⟩ := e j
  w810170 l e (fun _ k => (sup_le (c := v568754 (W.d j b) _) (fun _ m => ⟨l (le_sup_left (a := W.S j) m), le_sup_left (a := W.S j) (w750049 A m)⟩)
    (fun x m => ⟨l (le_sup_right (a := W.S j) m), (show W.d j b x = 0 from w897780 m).symm ▸ zero_mem _⟩) k).2) m
theorem w783067 (m : a ∈ W.S j ⊔ W.S j') : W.d j b a ∈ W.S j ⊔ W.S j' := w810170 le_sup_left
  (w907203 _ (A.w455429 w150567 (A.w096560 j)) (A.w855678 le_rfl j') _) (fun _ k => le_sup_left (a := W.S j) (w750049 A k)) m
variable (h : w940399 D D d α)
include h
theorem w927078 : W.w573637 ⊤ d := ⟨A.w895915 _ ⟨by have := h.1; positivity, dvd_mul_right _ _⟩, fun α k i l => (A.val d α k i l).1⟩
theorem w213170 : W.S j ≤ Qq W O d α j j' ∧ W.pS α (W.S j') ≤ Qq W O d α j j' :=
  ⟨le_inf (A.w936024 (dvd_mul_right _ _)) ((le_sup_left.trans le_sup_left).trans w708049),
    le_inf (fun _ ⟨_, m, e⟩ => e ▸ A.w470172 h (A.w936024 dvd_rfl m)) ((le_sup_right.trans le_sup_left).trans w708049)⟩
section
variable (o : W.w573637 O d)
include o
theorem v037707 (l) : W.ζ 1 l / W.ζ α (W.i j') ∈ W.w473227 (W.pS α (W.S j') ⊔ w220534 W.F O) := by
  rw [← w840396 h, ← (A.w692588 _ _ _ _ h (w991288 h)).1]
  exact w549229 (W.π α : W.F →+* W.F) (fun x m => w708049 (w044465 x (A.w112907 m))) (o.2 _ (w991288 h) _ l)
theorem w074287 : (W.h (W.i j) j' α)⁻¹ ∈ Qq W O d α j j' := ⟨w804615 (A.w936046 h), w768119 (sup_le_sup_right le_sup_right _) (by
  obtain ⟨e, k⟩ := A.w037540 h (W.i j) j'
  rw [k, mul_inv, ← inv_pow, inv_div, ← map_inv₀]
  exact mul_mem (pow_mem (v037707 A h o _) e) (w708049 (le_sup_left (a := W.pS α _) ⟨_, (A.w842204.1 le_rfl).2.2, rfl⟩)))⟩
theorem w125947 : ∃ m, Qq W O d α j j' ≤ w661122 (W.S j ⊔ W.B O (3 * d ^ 2) (W.i j)) (W.h (W.i j) j' α) m := by
  have w : ∀ l, W.ζ α l / W.ζ 1 (W.i j) ∈ W.w473227 (W.S j ⊔ w220534 W.F O) := fun l => w768119 A.w112907 (o.2 α h _ l)
  have m : W.h (W.i j) j' α ∈ _ := v132512 w208822 w _
  have s1 := (le_sup_left.trans w708049).trans (w151181 m)
  rw [w555267 A (dvd_mul_right _ _)]
  exact ⟨⟨A.w936046 h, m⟩, fun a u => (w137668 m (sup_le (sup_le s1 (A.w262106 h (A.w096560 j) (fun a => s1 (A.w011437 a))
    (s1 (A.w842204.1 le_rfl).2.1) (fun l => w151181 _ (w l)) (w116771 _))) ((le_sup_right.trans w708049).trans (w151181 m))) u.2).imp
      fun n k => ⟨mul_mem (pow_mem (A.w936046 h) n) u.1, k⟩⟩
theorem w810979 (u : a ∈ Qq W O d α j j') : W.d j b a ∈ Qq W O d α j j' := by
  obtain ⟨m, k⟩ := w125947 A h o (j := j) (j' := j')
  have l : W.S j ⊔ W.B O (3 * d ^ 2) (W.i j) ≤ Qq W O d α j j' := (w555267 A (dvd_mul_right _ _)).le.trans
    (inf_le_inf_left _ (w768119 (sup_le_sup_right le_sup_left _)))
  have l' : _ ≤ v568754 (W.d j b) _ := fun _ m => ⟨l m, l (w006465 A o.1 m)⟩
  exact (w141192 m (A.w455429 h (A.w096560 j)) l' (w645033 (l' m) (w074287 A h o)) (k u)).2
end
theorem w284874 (l : W.S j ≤ (w943703 δ).toSubring) : Qq W ⊤ d α j j' ≤ (w943703 δ).toSubring := by
  obtain ⟨m, k⟩ := w125947 A h (w927078 A h) (j := j) (j' := j')
  have l' := (w555267 A (dvd_mul_right 3 (d ^ 2))).le.trans fun _ u => w520962 (sup_le l (w897780 (O := ⊤))) u.2
  exact k.trans (w141192 m (A.w455429 h (A.w096560 j)) l' ((w943703 δ).inv_mem (l' m)))
theorem v511422 : (of fun b i => W.d j i (W.π α ((W.P j').t b))) * w473444 W α j j' = 1 := mul_eq_one_comm.1 (Matrix.ext fun c i => by
  obtain ⟨δ, e⟩ : ∃ δ : Derivation ℤ W.F W.F, ∀ a, δ a = W.d j i a - ∑ b, W.d j i (W.π α ((W.P j').t b)) *
      W.π α (W.d j' b ((W.π α).symm a)) := ⟨W.d j i - ∑ b, W.d j i (W.π α ((W.P j').t b)) • w853000 (W.d j' b) (W.π α).toRingEquiv,
    fun a => congrArg (_ - ·) (w704916.P.w398810 _ _ a)⟩
  have k : ∀ l, W.ζ 1 l / W.ζ α (W.i j') ∈ w943703 δ := fun l => w520962 (sup_le (by
    rintro _ ⟨x, m, rfl⟩
    refine (e _).trans (sub_eq_zero.2 ((((A.hk j j' d α h).1.ext i).2 ⟨x, m⟩).trans (Finset.sum_congr rfl fun b _ =>
      congrArg (_ * W.π α ·) (((A.w368920 j').2.2.2.1 b _).trans (congrArg _ ((W.π α).symm_apply_apply x).symm)))))) w897780)
    (v037707 A h (w927078 A h) l)
  have w456038 : ∀ a, W.κ a ∈ (w943703 δ).toSubring := fun a => w897780 (A.w751288 ⊤ a)
  have w475049 : ∀ l, W.f (W.i j) l ∈ (w943703 δ).toSubring := fun l =>
    (div_div_div_cancel_right₀ (A.w409804 h (A.w096560 j')) _ _ ▸ div_mem (k l) (k (W.i j)) : _ / _ ∈ w943703 δ)
  have : δ _ = 0 := A.w842204.2 ⟨⟨w456038, w475049⟩, (w943703 δ).inv_mem (natCast_mem _ N), (w943703 δ).inv_mem (v132512 w456038 w475049 _)⟩ ((W.P j).t c).2
  rw [e, sub_eq_zero, ← (A.w368920 j).2.2.2.1, ((A.w368920 j).2.1.dt i c).1] at this
  rw [Matrix.mul_apply, one_apply, Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  exact this.symm.trans ((em (i = c)).elim (fun z => by simp [z]) fun z => by simp [z, show ¬c = i from Ne.symm z]))
variable (int : w704916.w299484)
include int
theorem w320738 (l : W.S j ≤ S) (l' : W.pS α (W.S j') ≤ S) (t : ∀ b, ∀ a ∈ S, W.d j b a ∈ S) (J : ∀ a b, w473444 W α j j' a b ∈ S) (a b) :
    (W.c j j' α)⁻¹ a b ∈ S ∧ W.c j j' α a b ∈ S := ((int _ _ _ _ _ _ _ _ _ _ _ _ (A.w368920 j).2.1 (A.w368920 j').2.1 (A.hk j j' d α h).1
  (v511422 A h)).2 S (fun _ ⟨x, e⟩ => e ▸ l x.2) (fun _ ⟨x, e⟩ => l' ⟨x, x.2, e⟩) t J a b).symm
theorem w005662 (o : W.w573637 O d) : ∀ a b, (W.c j j' α)⁻¹ a b ∈ Qq W O d α j j' ∧ W.c j j' α a b ∈ Qq W O d α j j' :=
  w320738 A h int (w213170 A h).1 (w213170 A h).2 (fun _ _ => w810979 A h o) fun a b => ⟨w002804.2 fun γ m => by
    have := congrArg (·.map (W.π (w277309 γ.1))) (v511422 A h (j := j) (j' := j'))
    simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at this
    rw [show (of fun b i => W.d j i (W.π α ((W.P j').t b))).map (W.π (w277309 γ.1)) = of fun b i => W.d j i (W.π α ((W.P j').t b)) from
      Matrix.ext fun b i =>
      w002804.1 (w810979 A h o ((w213170 A h).2 ⟨_, ((W.P j').t b).2, rfl⟩)).1 γ m] at this
    exact Matrix.ext_iff.2 (left_inv_eq_right_inv (mul_eq_one_comm.1 this) (v511422 A h)) a b,
  by
    have l : W.pS α (W.S j' ⊔ W.pS α⁻¹ (W.S j)) ≤ W.S j ⊔ W.pS α (W.S j') := map_le_iff_le_comap.2 (sup_le
      (fun x m => (le_sup_right : _ ≤ W.S j ⊔ W.pS α (W.S j')) (w261893.2 ⟨x, m, rfl⟩)) (by
        rintro _ ⟨x, m, rfl⟩
        exact (le_sup_left : _ ≤ W.S j ⊔ W.pS α (W.S j')) (show W.π α (W.π α⁻¹ x) ∈ W.S j from (A.v914241 h x).symm ▸ m)))
    exact w549229 (W.π α : W.F →+* W.F) (fun x m => w708049 (sup_le_sup_right l _ (w044465 x m))) (w810979 A (w991288 h) o
      ((w213170 A (w991288 h)).2 (w261893.2 ⟨_, ((W.P j).t a).2, (W.π α).eq_symm_apply.2 (A.v914241 h _)⟩))).2⟩
omit A h

theorem v675756 : w672629 := fun D C s K W l H N A j j' => by
  refine ⟨fun b a u => ?_, fun γ m => ?_, fun d α h => ⟨w927078 A h, fun O o => ⟨w005662 A h int o, A.w455429 h (A.w096560 j), w074287 A h o,
    (w213170 A h).2, fun a u => (w125947 A h o).elim fun m k => (k u).imp fun n k => by
      rw [pow_succ' (W.h _ _ _) n, mul_assoc]; exact mul_mem m k⟩⟩⟩
  · obtain ⟨M, m, k⟩ := A.w441847 a
    exact ((w555267 A m.2).le (w006465 A (A.w895915 M m) ((w555267 A m.2).ge ⟨k, u⟩))).2
  have f : ∀ a ∈ W.S j' ⊔ W.S j, W.π (w277309 γ.1) a = a := fun a u => w002804.1 (sup_le (A.w936024 dvd_rfl) (A.w936024 dvd_rfl) u) γ m
  refine w320738 A (w316940 m) int le_sup_left (fun _ ⟨x, u, e⟩ => le_sup_right (a := W.S j) ((e.symm.trans (A.w543339 m u)).symm ▸ u))
    (fun _ _ => w783067 A) fun a b => ?_
  have := w783067 A (b := b) (le_sup_right (a := W.S j') ((W.P j).t a).2)
  rw [w473444, of_apply, (W.π _).symm_apply_eq.2 (A.w543339 m ((W.P j).t a).2).symm, f _ this, sup_comm]
  exact this
omit int
theorem w975370 (A : W.w706838 H N) {σ u Ψ} (f : v050344 K σ) (t : W.w696799 σ u Ψ) {e e' : W.F →+* W.F} (k : ∀ a, e (W.κ a) = W.κ a)
    (k' : ∀ a, e' (W.κ a) = W.κ a) (q : ∀ l, Ψ (e (W.f (W.i j) l)) = e' (W.f (W.i j) l)) : ∀ a ∈ W.S j, Ψ (e a) = e' a := by
  have w456038 : ∀ a, W.κ a ∈ ((Ψ.toRingHom.comp e).eqLocusField e').toSubring := fun a => by
    obtain ⟨c, p, -, r⟩ := A.w927159 a
    show Ψ (e _) = _
    rw [k, k', r]
    exact t.cs c c (p ▸ (f _ (a : K).2).symm)
  exact A.w842204.2 ⟨⟨w456038, q⟩, Subfield.inv_mem _ (natCast_mem _ N), Subfield.inv_mem _ (v132512 w456038 q _)⟩
theorem w245788 (A : W.w706838 H N) {σ u Ψ y y' z} (t : W.w696799 σ u Ψ) (m : C.w180751 σ y y' u) (e : W.w820043 y a z) : W.w820043 y' (Ψ a) (σ z) :=
  let ⟨M, k, v⟩ := A.w441847 a; (t.lv M k a).2 v y y' u z m w608540 e
theorem w007717 (A : W.w706838 H N) {σ u y y'} (f : v050344 K σ) (m : C.w180751 σ y y' u) (l : W.S j ≤ W.L y) : W.S j ≤ W.L y' := fun a k => by
  obtain ⟨Ψ, t⟩ := A.act σ y y' u f m
  have := (w245788 (a := a) A t m (w464624 (C.wf _ _ _ _ m).1 ⟨a, l k⟩)).v509008
  rwa [show Ψ a = a from w975370 A f t (e := .id _) (e' := .id _) (fun _ => rfl) (fun _ => rfl) (t.fx _) a k] at this
theorem w483260 (A : W.w706838 H N) {y} (m : y ∈ D.X) (l : W.S j ≤ W.L y) {g g' : w427199 s.N ℂ} (e : g * W.E j y = g' * W.E j y) : g = g' := by
  obtain ⟨⟨k, a⟩, b, -⟩ := A.fr j y _ (w809121 m l)
  have : LinearMap.range (W.E j y).mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq (((rank_mul_eq_right_of_isUnit_det k _
    ((isUnit_iff_isUnit_det k).1 a.1.1)).symm.trans (b k a).1.1).trans (Module.finrank_fin_fun ℂ).symm)
  refine mulVec_injective (funext fun v => ?_)
  obtain ⟨w, rfl⟩ := LinearMap.range_eq_top.1 this v
  rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, e]
theorem w043961 (int : w704916.w299484) (w754151 : w397094) : w749992 := fun D C s K W l H N A j j' σ d α β y y' u u' f h m m' w265582 => by
  obtain ⟨β', h', k, -⟩ := (w754151 D C σ d α y y' u h m).1 _ _ m'
  obtain rfl := ((w754151 D C σ d α y y' u h m).2.1 _ _ _ _ m' w265582).1 _ k
  obtain ⟨Ψ, t⟩ := A.act σ y y' u f m
  have z := t.hk d α β' _ _ _ h h' m' w265582
  have s1 : ∀ a ∈ W.S j, Ψ a = a := w975370 A f t (e := .id _) (e' := .id _) (fun _ => rfl) (fun _ => rfl) (t.fx _)
  have s2 : ∀ a ∈ W.S j', Ψ (W.π α a) = W.π β' a := w975370 A f t (e := W.π α) (e' := W.π β') A.w635633 A.w635633 fun l => by
    show Ψ (W.π α _) = W.π β' _
    rw [A.w254677 h, A.w254677 h', ← div_div_div_cancel_right₀ (A.w096560 j), map_div₀, z, z, div_div_div_cancel_right₀ (A.w096560 j)]
  have w624511 : ∀ b, ∀ a ∈ Qq W ⊤ d α j j', Ψ (W.d j b a) = W.d j b (Ψ a) := fun b a v => Ψ.eq_symm_apply.1 (sub_eq_zero.1
    (w284874 A h (δ := W.d j b - w853000 (W.d j b) Ψ.symm) (fun x k => sub_eq_zero.2 (Ψ.eq_symm_apply.2
      ((s1 _ (w750049 A k)).trans (congrArg _ (s1 x k).symm)))) v))
  have c : (W.c j j' α).map Ψ.toRingHom = W.c j j' β' := by
    have r := (A.hk j j' d α h).1
    have r' := (A.hk j j' d β' h').1
    have e1 : Ψ.toRingHom.comp (W.S j).subtype = (W.S j).subtype := RingHom.ext fun a => s1 _ a.2
    have e2 : Ψ.toRingHom.comp ((W.π α : W.F →+* W.F).comp (W.S j').subtype) = (W.π β' : W.F →+* W.F).comp (W.S j').subtype :=
      RingHom.ext fun a => s2 _ a.2
    have w694113 : ∀ i a, Ψ.toRingHom (W.d j i ((W.π α : W.F →+* W.F).comp (W.S j').subtype a)) =
        W.d j i ((W.π β' : W.F →+* W.F).comp (W.S j').subtype a) := fun i a =>
      (w624511 i _ ((w213170 A h).2 ⟨_, a.2, rfl⟩)).trans (congrArg _ (s2 _ a.2))
    have w033666 : ∀ i, ((W.c j j' α).map (W.d j i)).map Ψ.toRingHom = ((W.c j j' α).map Ψ.toRingHom).map (W.d j i) := fun i =>
      Matrix.ext fun a b => w624511 i _ (w005662 A h int (w927078 A h) a b).2
    refine (int _ _ _ _ _ _ _ _ _ _ _ _ (A.w368920 j).2.1 (A.w368920 j').2.1 r' (v511422 A h')).1 _ ?_
    generalize (W.π α : W.F →+* W.F).comp (W.S j').subtype = φ at *
    generalize (W.π β' : W.F →+* W.F).comp (W.S j').subtype = φ' at *
    generalize (W.S j).subtype = φ₀ at *
    generalize Ψ.toRingHom = ψ at *
    have m1 : ∀ {p q : Type} (X : Matrix p q _), (X.map φ₀).map ψ = X.map φ₀ := fun X => congrArg (X.map ·) (congrArg DFunLike.coe e1)
    have w066881 : ∀ {p q : Type} (X : Matrix p q _), (X.map φ).map ψ = X.map φ' := fun X => congrArg (X.map ·) (congrArg DFunLike.coe e2)
    refine ⟨r'.ext, ⟨r.lie.1.map ψ.mapMatrix, ?_⟩, ?_, fun i => ?_, ?_⟩
    · have := w704916.P.w410337 r.lie.2 ψ
      simp only [m1, w066881] at this
      exact this
    · have := congrArg (ψ ∘ ·) r.w392085
      simp only [w704916.w544874.ad, w704916.P.w101144, w704916.P.w100215, w066881, map_comp_sub, ← Function.comp_assoc, ← RingHom.coe_comp, e1, e2] at this
      exact this
    · have := congrArg ψ.mapMatrix (r.flat i)
      rw [map_add, map_mul, map_mul, w704916.w544874.v748064, map_sum] at this
      simp only [RingHom.mapMatrix_apply, w033666, m1, Matrix.map_smul' _ _ _ ψ.map_mul, w066881, w694113] at this
      exact this
    · have := congrArg (·.map ψ) r.jac
      simp only [Matrix.map_mul, m1, w066881] at this
      exact this.trans (congrArg (· * _) (Matrix.ext fun b i => w694113 i _))
  have c1 : ∀ a b z, W.w820043 y (W.c j j' α a b) z → W.w820043 y' (W.c j j' β' a b) (σ z) := fun a b z e => c ▸ w245788 A t m e
  refine ⟨h', c1, fun i l w e => z i l ▸ w245788 A t m e, fun g g' k l l' e => ?_⟩
  obtain ⟨c₀, p, q⟩ := (A.hk j j' d α h).2 y (C.wf _ _ _ _ m).1 l l'
  obtain ⟨c₁, p', q'⟩ := (A.hk j j' d β' h').2 y' (C.wf _ _ _ _ m).2.1 (w007717 A f m l) (w007717 A f m' l')
  rw [Matrix.mul_assoc, q, ← Matrix.mul_assoc, ← Matrix.mul_assoc] at e
  rw [Matrix.mul_assoc, q', ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.map_mul, ← w483260 A (C.wf _ _ _ _ m).1 l e,
    Matrix.map_mul, show c₁ = c₀.map σ from Matrix.ext fun a b => (p' a b).v584265 (c1 a b _ (p a b))]
end w581521.w167885.w544509
