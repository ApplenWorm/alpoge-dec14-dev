import P.M73067
import P.M69830
import P.M77653
import P.M64142
import P.M99357

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w209888.w771673
open MvPolynomial hiding funext
open Matrix Complex w581521.Z.v080436 w581521.w240050.K
open w581521.L (w656176 w283727 w764984 w926741 w229411 w932100)
open w581521.w234091 (w912113 w303234 w587449 w608540 w014140)
open w581521.w964983 (w731612 w379299)
open w581521.w964983.P (w902096 w963817 v834731)
open w581521.v783488 (w122178)
open w581521.w240050 (v276258)
open w810138.F (w357546 v343061)
variable {D : w063846} {Γ Γ' : Subgroup (w473129 D.n)} {M N k j : ℕ} {f : w295602 D.n ℝ → ℂ} {g g' : w427199 D.n ℝ} {β γ δ : w473129 D.n}
  {x y : w295602 D.n ℝ} {U : w508236 D.n} {B : Set (w295602 D.n ℝ)}

theorem w779923 (D : w063846) (Γ : Subgroup (w473129 D.n)) : w265480 (v208596 D Γ) :=
  ⟨fun c => ⟨(w902096 D).algebraMap_mem c, fun _ _ _ _ => by rw [pow_zero, one_mul]⟩,
    fun k => ⟨(w902096 D).zero_mem, fun _ _ _ _ => (mul_zero _).symm⟩,
    fun k f a g b => ⟨(w902096 D).add_mem a.1 b.1, fun γ c y m => by rw [Pi.add_apply, Pi.add_apply, a.2 γ c y m, b.2 γ c y m, mul_add]⟩,
    fun j k f a g b => ⟨(w902096 D).mul_mem a.1 b.1, fun γ c y m => by
      rw [Pi.mul_apply, Pi.mul_apply, a.2 γ c y m, b.2 γ c y m]; ring⟩⟩
theorem w618240 (h : Γ ≤ Γ') : v208596 D Γ' k ⊆ v208596 D Γ k := fun f a => ⟨a.1, fun γ c => a.2 γ (h c)⟩
theorem w161120 {κ : Type} [Fintype κ] {θ : w295602 D.n ℝ → κ → ℂ} {𝒯} (h : D.Base M θ 𝒯) : ∃ k₀, w512839 D.X θ 𝒯 (v208596 D (D.w499190 M)) k₀ :=
  h.full.imp fun k a => ⟨w779923 _ _, ⟨h.model, a.1, fun i => by
    have := (a.2 1 fun y => θ y i).2 ⟨_, isHomogeneous_X ℂ i, fun y _ => (eval_X _).symm⟩
    rw [mul_one] at this
    exact this⟩, fun j f b => (a.2 j f).1 b⟩
theorem w753831 (h : D.w346320 B) (n : B.Nonempty) : w669487 (v208596 D Γ) B := ⟨n, fun _ _ f a g b => h f g a.1.1 b.1.1⟩
theorem w884074 (h : y ∈ B) : y ∈ w059429 Γ B := ⟨1, one_mem _, y, h, (v834731 y).symm⟩
theorem w250030 (h : y ∈ D.X) : y ∈ D.v460018 U y := ⟨h, by rw [sub_self]; exact zero_mem _⟩
theorem w054268 (h : f ∈ v208596 D Γ k) (b : B ⊆ D.X) (z : ∀ y ∈ B, f y = 0) : ∀ y ∈ w059429 Γ B, f y = 0 := by
  rintro _ ⟨γ, a, y, m, rfl⟩
  rw [h.2 γ a y (b m), z y m, mul_zero]
theorem w858094 (h : γ ∈ D.w499190 M) : γ ∈ D.w499190 1 := w912113 (one_dvd M) h
theorem w155822 (b : β ∈ D.w499190 N) (h : γ ∈ D.w499190 M) : β * γ * β⁻¹ ∈ D.w499190 M :=
  (w257436 (mul_mem (w858094 b) (w858094 h)) (w858094 b)).2 (by simpa only [mul_one, Units.val_mul] using w587449 (w608540 (A := β.1)) (w751940 h))
theorem w403989 (h : γ ∈ D.w499190 3) (h' : δ ∈ D.w499190 3) (m : y ∈ D.X) (e : v089970 γ y = v089970 δ y) : γ = δ :=
  inv_mul_eq_one.1 (congrArg Subtype.val (w964983.P.v456095 w229411 dvd_rfl m ⟨γ⁻¹ * δ, mul_mem (inv_mem h) h'⟩
    (by rw [w963817, ← e, w303234])))
theorem w517735 (M0 : 0 < M) (h : D.w499190 M ≤ Γ) (h' : Γ' ≤ D.w499190 N) : ∃ (Q : Type) (_ : Fintype Q) (r : Q → w473129 D.n),
    (∀ q, r q ∈ Γ') ∧ (∀ γ ∈ Γ', ∃ q, γ * (r q)⁻¹ ∈ Γ) ∧ ∀ q q', r q * (r q')⁻¹ ∈ Γ → q = q' := by
  haveI : NeZero M := ⟨M0.ne'⟩
  have k : ∀ q q' : Γ' ⧸ Γ.subgroupOf Γ', q.out.1⁻¹ * q'.out.1⁻¹⁻¹ ∈ Γ → q = q' := fun q q' a => by
    rw [inv_inv] at a
    exact q.out_eq'.symm.trans ((QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 a)).trans q'.out_eq')
  haveI := Finite.of_injective (fun q : Γ' ⧸ Γ.subgroupOf Γ' => (q.out.1⁻¹).1.map (Int.castRingHom (ZMod M))) fun q q' e =>
    k q q' (h ((w257436 (h' (inv_mem q.out.2)) (h' (inv_mem q'.out.2))).2 (w014140.2 e)))
  refine ⟨_, Fintype.ofFinite _, fun q => q.out.1⁻¹, fun q => inv_mem q.out.2, fun γ c =>
    ⟨QuotientGroup.mk (⟨γ, c⟩⁻¹ : Γ'), ?_⟩, k⟩
  have := Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1
    (QuotientGroup.out_eq' (QuotientGroup.mk (⟨γ, c⟩⁻¹ : Γ') : Γ' ⧸ Γ.subgroupOf Γ')).symm)
  rw [inv_inv] at this ⊢
  exact this
theorem w959885 (w925231 : w006228) (al : w655437) (M0 : 0 < M) (w654583 : 3 ∣ M) (h : D.w496948 U x) (m : y ∈ D.X) (n : y ∉ w059429 (D.w499190 M) (D.v460018 U x)) :
    ∃ j, ∃ f ∈ v208596 D (D.w499190 M) j, (∀ z ∈ w059429 (D.w499190 M) (D.v460018 U x), f z = 0) ∧ f y ≠ 0 := by
  obtain ⟨r, θ, 𝒯, b⟩ := w925231 D M M0 w654583
  obtain ⟨K, G⟩ := w161120 b
  obtain ⟨_, ⟨d, P, p, -, rfl⟩, a⟩ := (w278335.1 (al D M _ θ 𝒯 M0 w654583 b U x h).1.1).2 y m n
  exact ⟨_, _, v185148 G.w779923 G.w457948.2.2 p, a⟩
theorem w731930 (b : β ∈ D.w499190 N) (h : D.w496948 U x) : ∃ U', D.w496948 U' (v089970 β x) ∧ v089970 β '' D.v460018 U x = D.v460018 U' (v089970 β x) := by
  have := L.w748808 D D _ U x (w287438 b) h
  rw [show w343542 (w430843 β) *ᵥ x = v089970 β x from w442933 β x, v286093.w555126] at this
  exact ⟨_, this.1, this.2.1⟩

theorem w495463 (w925231 : w006228) (al : w655437) (w456038 : w810138.F.v575289) (w475049 : w810138.F.v952115) (w595371 : w810138.F.w738794) (w924829 : F.w311857) : w226838 := by
  intro D M w r z Δ U x E h
  obtain ⟨-, M0, w654583, w579066, -⟩ := E.pos
  obtain ⟨_, θ, 𝒯, b⟩ := w925231 D M M0 w654583
  obtain ⟨K, G⟩ := w161120 b
  obtain ⟨s, d⟩ := al D M _ θ 𝒯 M0 w654583 b U x h
  obtain ⟨c₀, n⟩ := Function.ne_iff.1 (b.model.ne x h.1)
  have w625762 : x ∈ D.v460018 U x := w250030 h.1
  obtain ⟨J, w513829⟩ := ((w456038 _ _ (((w475049 _ _ _ θ 𝒯 b.model).2 c₀).1 _ s ⟨x, w884074 w625762, n⟩).1).1 _).1
    (d.symm.trans ((w595371 _ _ _ θ 𝒯 b.model).2 _ c₀ s ⟨x, w884074 w625762, n⟩)).le
  have ir := (w924829 D U x h).2.2.2.2.2.2.2.1
  have w034423 : D.v460018 U x ⊆ D.X := fun _ a => a.1
  generalize D.v460018 U x = B at *
  generalize D.w457948 U x = e at *
  obtain ⟨ε, hε⟩ : ∃ ε : w295602 D.n ℝ → w902096 D →ₐ[ℂ] ℂ, ∀ y f, ε y f = f.1 y :=
    ⟨fun y => (Pi.evalAlgHom ℂ (fun _ => ℂ) y).comp (w902096 D).val, fun _ _ => rfl⟩
  have pr : (⨅ y ∈ B, RingHom.ker (ε y)).IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun a => one_ne_zero
    ((map_one _).symm.trans (Ideal.mem_iInf.1 (Ideal.mem_iInf.1 a x) w625762)), fun {f g} a => by
      simp only [Ideal.mem_iInf, RingHom.mem_ker, hε] at a ⊢
      exact ir _ _ f.2.1 g.2.1 a⟩
  obtain ⟨R, _, _, _, π, hπ⟩ : ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra ℂ R) (π : w902096 D →ₐ[ℂ] R),
      ∀ f, π f = 0 ↔ ∀ y ∈ B, ε y f = 0 := ⟨_, _, Ideal.Quotient.isDomain _, _, Ideal.Quotient.mkₐ ℂ (⨅ y ∈ B, RingHom.ker (ε y)),
        fun f => Ideal.Quotient.eq_zero_iff_mem.trans (by simp only [Ideal.mem_iInf, RingHom.mem_ker])⟩
  have e1 : ∀ {σ : Type} (u : σ → w902096 D) y P, ε y (aeval u P) = eval (fun i => (u i).1 y) P := fun u y P =>
    (comp_aeval_apply u (ε y) P).trans (congrArg (aeval · P) (funext fun i => hε y _))
  have e2 : ∀ {σ : Type} (u : σ → w902096 D) P, aeval (π ∘ u) P = π (aeval u P) := fun u P => (comp_aeval_apply u π P).symm
  obtain ⟨I, hI⟩ := w220633 (π ∘ fun i => ⟨_, (E.w357546 i).1⟩) (π ∘ fun i : Fin (e + 1) => ⟨_, b.w499379 (Fin.cons (α := fun _ => _) c₀ J i)⟩)
    w579066 G.w457948.2.1 (fun m P p a => by
      simp only [e2, hπ, e1] at a
      have q : ∀ u : Fin (e + 1) → ℂ, u 0 ≠ 0 → eval (fun i => u (Fin.succ i) / u 0) (aeval (Fin.cons 1 MvPolynomial.X) P :
          MvPolynomial (Fin e) ℂ) = (u 0)⁻¹ ^ m * eval u P := fun u n =>
        (comp_aeval_apply _ (aeval _) P).trans ((congrArg (aeval · P) (funext (Fin.cases
          ((map_one _).trans (inv_mul_cancel₀ n).symm) fun i => (aeval_X _ i).trans (div_eq_inv_mul _ _)))).trans (v081207 p _ u))
      have z := w513829 (aeval (Fin.cons 1 MvPolynomial.X) P) (by
        rintro _ ⟨y, ⟨m, n⟩, rfl⟩
        exact (eval_rename _ _ _).trans ((q (fun i => θ y (Fin.cons (α := fun _ => _) c₀ J i)) n).trans (mul_eq_zero_of_right _
          (w054268 (v185148 G.w779923 (fun i => G.w457948.2.2 (Fin.cons (α := fun _ => _) c₀ J i)) p) w034423 a y m))))
      refine (mul_eq_zero.1 (MvPolynomial.funext fun u => ?_ : MvPolynomial.X 0 * P = 0)).resolve_left (X_ne_zero _)
      rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_left]
      exact fun n => (mul_eq_zero.1 ((q u n).symm.trans (by rw [z, map_zero]))).resolve_left (pow_ne_zero _ (inv_ne_zero n)))
    fun i => by
      obtain ⟨P, p1, p2, w042049⟩ := E.int M K _ M0 (mul_comm K w ▸ w857491 G.w779923 (G.w457948.2.2 (Fin.cons (α := fun _ => _) c₀ J i)) w)
      refine ⟨P, p1, fun m => (p2 m).1, ?_⟩
      rw [Function.comp_apply, ← map_pow, show (aeval (π ∘ _)).toRingHom = π.toRingHom.comp (aeval _).toRingHom from
        RingHom.ext (e2 _)]
      refine (Polynomial.hom_eval₂ P _ π.toRingHom _).symm.trans ((hπ _).2 fun y m =>
        (Polynomial.hom_eval₂ P _ (ε y).toRingHom _).trans (Eq.trans ?_ (w042049 y (w034423 m))))
      exact congrArg₂ (P.eval₂ · ·) (RingHom.ext (e1 _ y)) (hε y _)
  exact ⟨I, fun m P p a => hI m P p ((e2 (fun i => ⟨_, (E.w357546 (I i)).1⟩) P).trans ((hπ _).2 fun y m => (e1 _ y P).trans (a y m)))⟩

variable (cn : w731612)
include cn
theorem w453855 (a : w379299 D g) (a' : w379299 D g') (c : γ ∈ D.w499190 N) (e : g * w656176 ℝ γ = w656176 ℝ δ * g')
    (h : ∀ y ∈ D.X, f (v089970 δ y) = D.w825404 (δ.1.map Int.cast) y ^ k * f y) (m : y ∈ D.X) :
    v276258 D g k f (v089970 γ y) = D.w825404 (γ.1.map Int.cast) y ^ k * v276258 D g' k f y := by
  have z : ∀ γ : w473129 D.n, (w656176 ℝ γ).map ofReal = γ.1.map (Int.cast : ℤ → ℂ) := fun γ => Matrix.ext fun _ _ => ofReal_intCast _
  have e0 := congrArg (fun A => A.map ofRealHom) e
  simp only [Matrix.map_mul] at e0
  have e1 := ((w692588 cn (w818455 cn c) m).2 _).symm.trans ((congrArg (D.w825404 · y) e0).trans ((w692588 cn a' m).2 _))
  have e2 : D.w825404 (g.map ofReal) (v089970 γ y) * D.w825404 (γ.1.map Int.cast) y =
      D.w825404 (δ.1.map Int.cast) (g' *ᵥ y) * D.w825404 (g'.map ofReal) y := by rw [← z, ← z]; exact e1
  have w694113 : g *ᵥ v089970 γ y = v089970 δ (g' *ᵥ y) :=
    (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ y) e).trans (mulVec_mulVec _ _ _).symm)
  unfold v276258
  rw [w694113, h _ (a'.2 y m), mul_div_assoc', div_eq_div_iff (pow_ne_zero _ (w692588 cn a (w308752 c m)).1)
    (pow_ne_zero _ (w692588 cn a' m).1), mul_right_comm, ← mul_pow, ← e2, mul_pow]
  ring
theorem w296431 (a : w379299 D g) (m : y ∈ D.X) : v276258 D g k f y = 0 ↔ f (g *ᵥ y) = 0 :=
  div_eq_zero_iff.trans (or_iff_left (pow_ne_zero _ (w692588 cn a m).1))
theorem w265254 (ch : v783488.w832119) : w399240 := fun D => ⟨w779923 D, fun M κ _ θ 𝒯 => w161120, fun α Γ Γ' k f i _ l h a => by
  obtain ⟨c, -⟩ := ch D
  rw [show w926680.w871141 α = (w343542 α).map ofReal from Matrix.ext fun _ _ => (ofReal_ratCast _).symm]
  refine ⟨w719392 cn w764984 w926741 c (w011259 i) a.1, fun γ b y m => ?_⟩
  obtain ⟨δ, d, e⟩ := h γ b
  exact w453855 cn (w011259 i) (w011259 i) (l b) (show w343542 α * _ = _ * w343542 α by
    rw [← w555126, ← w555126, ← w932100, ← w932100]; exact congrArg w343542 e.symm) (a.2 δ d) m⟩
variable (c : w122178 D)
include c
theorem w504101 (b : β ∈ D.w499190 N) (h : f ∈ v208596 D (D.w499190 M) k) : v276258 D (w656176 ℝ β) k f ∈ v208596 D (D.w499190 M) k :=
  ⟨w719392 cn w764984 w926741 c (w818455 cn b) h.1, fun γ a y m => w453855 cn (w818455 cn b) (w818455 cn b) a
    (by rw [← w283727, ← w283727, inv_mul_cancel_right]) (h.2 _ (w155822 b a)) m⟩
theorem trace {Q : Type} [Fintype Q] {r : Q → w473129 D.n} (l : Γ' ≤ D.w499190 N) (r1 : ∀ q, r q ∈ Γ')
    (r2 : ∀ γ ∈ Γ', ∃ q, γ * (r q)⁻¹ ∈ Γ) (w080042 : ∀ q q', r q * (r q')⁻¹ ∈ Γ → q = q') (h : f ∈ v208596 D Γ k) :
    (fun y => ∑ q, v276258 D (w656176 ℝ (r q)) k f y) ∈ v208596 D Γ' k := by
  refine ⟨w964983.P.w473002 _ fun q => w719392 cn w764984 w926741 c (w818455 cn (l (r1 q))) h.1, fun γ a y m => ?_⟩
  choose π hπ using fun q => r2 _ (mul_mem (r1 q) a)
  have inj : Function.Injective π := fun q q' e => w080042 q q' (by
    convert mul_mem (hπ q) (inv_mem (hπ q')) using 1
    rw [e]; group)
  beta_reduce
  rw [Finset.mul_sum]
  exact Fintype.sum_bijective π (Finite.injective_iff_bijective.1 inj) _ _ fun q => w453855 cn (w818455 cn (l (r1 q)))
    (w818455 cn (l (r1 _))) (l a) (by rw [← w283727, ← w283727, inv_mul_cancel_right]) (h.2 _ (hπ q)) m
omit c

theorem w143850 (ch : v783488.w832119) (w603763 : v568754.w812411) (w925231 : w006228) : ∀ (D : w063846) Γ Γ' M B Z y₀ (s : Finset (w473129 D.n)), w816164 D Γ M → w816164 D Γ' M →
    B ⊆ D.X → w669487 (v208596 D (D.w499190 M)) B → y₀ ∈ B → w234091.w056596 D M Z → w059429 Γ Z = Z → (∀ a ∈ s, a ∈ Γ' ∧ v089970 a y₀ ∉ Z) →
    (∀ γ ∈ Γ', v089970 γ '' B ⊆ Z ∨ ∃ a ∈ s, γ * a⁻¹ ∈ Γ) → ∃ C, ∀ k m, v594145 (v208596 D Γ' (k + C)) B m →
      v594145 (v208596 D Γ k) (⋃ a ∈ s, v089970 a '' B) (s.card * m) := by
  rintro D Γ Γ' M B Z y₀ s ⟨M0, w654583, l1, w079641⟩ ⟨-, -, -, w166225⟩ w034423 ir w253539 cl inv hs w511153
  classical
  obtain ⟨c, -⟩ := ch D
  obtain ⟨Q, _, r, r1, r2, w080042⟩ := w517735 M0 l1 w166225
  obtain ⟨p1, p2, w042049⟩ := w603763 D Γ fun _ a => w858094 (w079641 a)
  obtain ⟨_, θ, 𝒯, b⟩ := w925231 D 3 three_pos dvd_rfl
  obtain ⟨K, G⟩ := w161120 b
  have w125775 := fun q => w308752 (w166225 (r1 q)) (w034423 w253539)
  have w425014 := fun q => w818455 cn (w166225 (r1 q))
  have w174531 : ∀ γ ∈ Γ, ∀ y, v089970 γ y ∈ Z → y ∈ Z := fun γ a y m => inv.le ⟨γ⁻¹, inv_mem a, _, m, (w303234 γ y).symm⟩
  obtain ⟨p, hp⟩ : ∃ p : Q → Prop, ∀ q, p q ↔ ¬ v089970 (r q) '' B ⊆ Z := ⟨_, fun _ => Iff.rfl⟩
  choose a a1 a2 using fun q : {q // p q} => (w511153 _ (r1 q)).resolve_left ((hp _).1 q.2)
  have cd : Fintype.card {q // p q} ≤ s.card := Finset.card_le_card_of_injOn a (fun q _ => a1 q)
    fun q _ q' _ e => Subtype.ext (w080042 _ _ (by
      convert mul_mem (a2 q) (inv_mem (a2 q')) using 1
      rw [e]; group))
  have w450000 : ∀ i : {q // p q}, ∃ j, 0 < j ∧ ∃ χ ∈ v208596 D Γ j, (∀ y ∈ Z, χ y = 0) ∧ χ (v089970 (r i) y₀) ≠ 0 ∧
      ∀ q, q ≠ i.1 → χ (v089970 (r q) y₀) = 0 := fun i => by
    obtain ⟨f, f1, f2, w207706⟩ := (w278335.1 ((p2 Z).2 ⟨cl.1, inv⟩)).2 _ (w125775 i) fun m => (hs _ (a1 i)).2
      (w174531 _ (a2 i) _ (by rwa [← w963817, inv_mul_cancel_right]))
    obtain ⟨g, g1, g2, w731638⟩ := w042049 _ (w125775 i) ((fun q => v089970 (r q) y₀) '' {q | q ≠ i.1}) (Set.image_subset_iff.2 fun q _ => w125775 q)
      (Set.toFinite _) (by
        rintro ⟨γ, u, _, ⟨q, v, rfl⟩, e⟩
        refine v (w080042 _ _ ?_).symm
        rwa [w403989 (w166225 (r1 i)) (mul_mem (w079641 u) (w166225 (r1 q))) (w034423 w253539) (e.trans (w963817 _ _ _).symm), mul_inv_cancel_right])
    obtain ⟨t, ht⟩ := Function.ne_iff.1 (b.model.ne _ (w125775 i))
    exact ⟨_, Nat.add_pos_right _ G.w457948.2.1, _, mul (w779923 D Γ) (mul (w779923 D Γ) ⟨p1 f1, f1.choose_spec.2.1⟩ ⟨p1 g1, g1.choose_spec.2.1⟩
      rfl) (w618240 w079641 (G.w457948.2.2 t)) rfl, fun y m => by rw [f2 y m, zero_mul, zero_mul], mul_ne_zero (mul_ne_zero w207706 g2) ht,
      fun q v => by rw [w731638 _ ⟨q, v, rfl⟩, mul_zero, zero_mul]⟩
  choose j w271445 χ₀ w747348 w583709 w462446 w810668 using w450000
  have w456038 : ∀ i : {q // p q}, ∃ χ ∈ v208596 D Γ (∏ i, j i), (∀ y ∈ Z, χ y = 0) ∧ χ (v089970 (r i) y₀) ≠ 0 ∧
      ∀ q, q ≠ i.1 → χ (v089970 (r q) y₀) = 0 := fun i => by
    have := (Finset.prod_pos fun l (_ : l ∈ Finset.univ.erase i) => w271445 l).ne'
    exact ⟨_, Finset.mul_prod_erase _ j (Finset.mem_univ i) ▸ w857491 (w779923 D Γ) (w747348 i) _, fun y m => by rw [w583709 i y m, zero_pow this],
      pow_ne_zero _ (w462446 i), fun q v => by rw [w810668 i q v, zero_pow this]⟩
  generalize ∏ i, j i = C at w456038
  choose χ c1 c2 w915672 w905775 using w456038
  refine ⟨C, fun k m h f hf => ?_⟩
  obtain ⟨u, u0, hu⟩ := w444589 h _ (fun i t => trace cn c w166225 r1 r2 w080042 (mul (w779923 D Γ) (hf t) (c1 i) rfl))
    ((Nat.lt_succ_of_le (Nat.mul_le_mul_right m cd)).trans_eq (Fintype.card_fin _).symm)
  have hF := v248192 (w779923 D Γ) Finset.univ u fun t _ => hf t
  refine ⟨u, u0, fun x m => ?_⟩
  obtain ⟨a₀, m0, y', m', rfl⟩ := Set.mem_iUnion₂.1 m
  obtain ⟨q₀, hq⟩ := r2 a₀ (hs _ m0).1
  have e := hF.2 _ hq _ (w308752 (w166225 (r1 q₀)) (w034423 m'))
  rw [← w963817, inv_mul_cancel_right] at e
  refine e.trans (mul_eq_zero_of_right _ ((w296431 cn (w425014 q₀) (w034423 m')).1 ((ir.2 _ _ _ (det (w779923 D _) fun i q : {q // p q} =>
    w504101 cn c (w166225 (r1 q)) (w618240 l1 (c1 i))) _ (w504101 cn c (w166225 (r1 q₀)) (w618240 l1 hF)) fun y m => mul_eq_zero.2
      (or_iff_not_imp_left.2 fun d => ?_)).resolve_left (fun z => ?_) y' m')))
  · exact congrFun (eq_zero_of_mulVec_eq_zero d (v := fun q => v276258 D (w656176 ℝ (r q)) k (fun y => ∑ t, u t * f t y) y)
      (funext fun i => (Fintype.sum_of_injective _ Subtype.val_injective _ (fun q => v276258 D (w656176 ℝ (r q)) C (χ i) y *
        v276258 D (w656176 ℝ (r q)) k (fun y => ∑ t, u t * f t y) y) (fun q v => mul_eq_zero_of_left ((w296431 cn (w425014 q) (w034423 m)).2
          (c2 i _ (by_contra fun n => v ⟨⟨q, (hp q).2 fun x => n (x ⟨y, m, rfl⟩)⟩, rfl⟩))) _) fun _ => rfl).trans (Eq.trans (by
            simp only [v276258, Finset.mul_sum, Finset.sum_div]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun q _ => by ring) (hu i y m))))
      ⟨q₀, (hp _).2 fun x => (hs _ m0).2 (inv.le ⟨_, hq, _, x ⟨y₀, w253539, rfl⟩, by rw [← w963817, inv_mul_cancel_right]⟩)⟩
  · have := z y₀ w253539
    rw [show (of fun i q : {q // p q} => v276258 D (w656176 ℝ (r q)) C (χ i) y₀) = diagonal fun i =>
      v276258 D (w656176 ℝ (r i.1)) C (χ i) y₀ from Matrix.ext fun i q => (eq_or_ne i q).elim (fun e => by rw [e, diagonal_apply_eq]; rfl)
        fun e => ((w296431 cn (w425014 q) (w034423 w253539)).2 (w905775 i q (Subtype.val_injective.ne e.symm))).trans (diagonal_apply_ne _ e).symm,
      det_diagonal] at this
    exact Finset.prod_ne_zero_iff.2 (fun i _ => mt (w296431 cn (w425014 i.1) (w034423 w253539)).1 (w915672 i)) this
theorem w173253 (ch : v783488.w832119) (w603763 : v568754.w812411) (w925231 : w006228) : w944365 := fun D Γ Γ' M B Z y₀ s l l' _ w034423 ir w253539 cl inv hs n0 w511153 => by
  obtain ⟨a, a1, a2⟩ := (w511153 1 (one_mem _)).resolve_left fun x => n0 (x ⟨y₀, w253539, v834731 y₀⟩)
  rw [one_mul] at a2
  refine (w143850 cn ch w603763 w925231 D Γ Γ' M B Z y₀ s l l' w034423 ir w253539 cl inv hs w511153).imp fun C h k m b f hf =>
    (h k m b f hf).imp fun u e => ⟨e.1, fun y n => ?_⟩
  have := (v248192 (w779923 D Γ) Finset.univ u fun t _ => hf t).2 _ a2 _ (w308752 (l'.2.2.2 (hs a a1).1) (w034423 n))
  rw [w303234] at this
  exact this.trans (mul_eq_zero_of_right _ (e.2 _ (Set.mem_biUnion a1 ⟨y, n, rfl⟩)))

end w581521.w209888.w771673
