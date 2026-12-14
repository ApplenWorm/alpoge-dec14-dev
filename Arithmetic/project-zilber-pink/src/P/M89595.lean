import P.M22643

set_option autoImplicit false
noncomputable section
namespace w581521.w556393
open Matrix w380013 w380013.K w380013.A w380013.w559729 MvPolynomial
open Lie (v298013)
open w933418 (w940399 v159054 v083616 Over w846758)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk mk_surjective)
variable {p m : ℕ} {R A B W O κ' : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing W] [CommRing O]

theorem v989340 (h : w590302 p O) (k : (w584435 p O).IsMaximal) {a : O} (n : a ≠ 0) : ∃ i u, IsUnit u ∧ a = p ^ i * u := by
  classical
  have e : ∃ i, ¬ (p : O) ^ (i + 1) ∣ a := not_forall.1 fun u => n (v750018 h fun i => (pow_dvd_pow _ i.le_succ).trans (u i))
  obtain ⟨u, r⟩ : (p : O) ^ Nat.find e ∣ a := by
    cases z : Nat.find e with
    | zero => simp
    | succ i => exact not_not.1 (Nat.find_min e (z ▸ i.lt_succ_self))
  exact ⟨_, u, w113031 h k fun ⟨c, q⟩ => Nat.find_spec e ⟨c, r.trans (by rw [q]; ring)⟩, r⟩
theorem v202846 (h : w590302 p O) (k : (w584435 p O).IsMaximal) : IsDomain O :=
  have : Nontrivial O := ⟨0, 1, fun u => k.ne_top ((Ideal.eq_top_iff_one _).2 (u ▸ zero_mem _))⟩
  have : NoZeroDivisors O := ⟨fun {a b} u => or_iff_not_imp_left.2 fun n => by
    obtain ⟨i, c, v, rfl⟩ := v989340 h k n
    exact ((h.1.pow i).mul v.isRegular).1 (u.trans (mul_zero _).symm)⟩
  NoZeroDivisors.to_isDomain O
theorem w673894 (h : IsAdicComplete (w584435 p A) A) {n : ℕ} (c : n.Coprime p) : IsUnit (n : A) := by
  obtain ⟨r, s, t⟩ := (Nat.isCoprime_iff_coprime.2 c).map (Int.castRingHom A)
  exact isUnit_of_mul_isUnit_right (w324479 h isUnit_one (b := r * n) ⟨-s, by simp only [eq_intCast, Int.cast_natCast] at t; linear_combination t⟩)
abbrev w882505 (t : Fin m → R) : MvPolynomial (Fin m) ℤ →+* R := eval₂Hom (Int.castRingHom R) t
theorem w144463 {t : Fin m → R} {t' : Fin m → B} {x : R →+* A} {y : B →+* A} (h : ∀ i, x (t i) = y (t' i)) : x.comp (w882505 t) = y.comp (w882505 t') :=
  ringHom_ext' (RingHom.ext_int _ _) fun i => by simpa using h i
theorem v034729 (w910061 : w748115) (w : w371044 p W) (h : w590302 p R) {t : Fin m → R} (w368920 : w377851 p (w882505 t)) : ∃ (U : w798693 p W m) (x : R →+* U.S),
    (∀ i, x (t i) = U.t i) ∧ ∀ (A : Type) [CommRing A] (j : W →+* A) (ξ : R →+* A), IsAdicComplete (w584435 p A) A →
      ∃ y : U.S →+* A, y.comp x = ξ ∧ y.comp U.j = j := by
  have := v202846 w.2.1 w.2.2.1
  obtain ⟨B, _, i, y, h1, h2, h3, h4⟩ := w910061 p _ R (MvPolynomial (Fin m) W) _ w.1 h w368920 (w882505 X) (IsRegular.of_ne_zero (by
    rw [← map_natCast C, Ne, C_eq_zero]; exact w.2.1.1.ne_zero))
  refine ⟨⟨B, i.comp C, fun l => i (X l), h1, (show i = eval₂Hom (i.comp C) fun l => i (X l) from
    ringHom_ext (by simp) (by simp)) ▸ h2⟩, y,
    fun l => by simpa using DFunLike.congr_fun h3 (X l), fun A _ j ξ c => ?_⟩
  obtain ⟨z, ⟨a, b⟩, -⟩ := h4 A (eval₂Hom j (ξ ∘ t)) ξ c (w144463 (by simp))
  exact ⟨z, b, RingHom.ext fun r => (DFunLike.congr_fun a _).trans (eval₂Hom_C _ _ r)⟩
theorem w530418 (el : w760503) (f670928 : w015664) (cl : w214240) (w : w371044 p W) (h : w590302 p R) {t : Fin m → R} (w368920 : w377851 p (w882505 t)) {U : w798693 p W m} {x : R →+* U.S}
    (w541791 : ∀ i, x (t i) = U.t i) (o : w590302 p O) (k : (w584435 p O).IsMaximal) (y : U.S →+* O) (v : κ' → O) (𝒪 : Set ((R →+* W) × (κ' → W))) (i : ℕ)
    (H : ∀ f : MvPolynomial (R ⊕ κ') W, (∀ o ∈ 𝒪, (p : W) ^ i ∣ f.eval₂ (.id W) (Sum.elim o.1 o.2)) →
      (p : O) ^ i ∣ f.eval₂ (y.comp U.j) (Sum.elim (y.comp x) v)) (F : MvPolynomial κ' U.S)
    (hF : ∀ o ∈ 𝒪, ∀ z ∈ U.w380327, z.comp x = o.1 → (p : W) ^ i ∣ F.eval₂ z o.2) : (p : O) ^ i ∣ F.eval₂ y v := by
  obtain ⟨f, f1, f2⟩ := id w368920
  obtain ⟨n, a, b, e1, e2⟩ := f670928 _ _ f f1
  choose s hs using mk_surjective (I := w584435 p R)
  have ev : ∀ (T : Type) [CommRing T] (z : U.S →+* T) (ξ : R → T) (u : κ' → T),
      ((∑ l, C (x (s (a l))) * X (.inl (s (b l)))) ^ i * rename Sum.inr F).eval₂ z (Sum.elim ξ u) =
        (∑ l, z (x (s (a l))) * ξ (s (b l))) ^ i * F.eval₂ z u := fun T _ z ξ u => by
    simp [eval₂_mul, eval₂_pow, eval₂_sum, eval₂_rename]
  have := cl p W m U w (R ⊕ κ') O y (Sum.elim (y.comp x) v) ((fun o => (o.1 ∘ t, Sum.elim o.1 o.2)) '' 𝒪) i k (fun g u => by
    have := H (rename (Sum.elim (Sum.inl ∘ t) id) g) fun o q => (u _ ⟨o, q, rfl⟩).trans (dvd_of_eq (by
      rw [eval₂_rename]; exact congrArg (g.eval₂ _) (funext (by rintro (_ | _) <;> rfl))))
    rw [eval₂_rename] at this
    exact this.trans (dvd_of_eq (congrArg (g.eval₂ _) (funext (by rintro (l | _); exacts [congrArg y (w541791 l), rfl]))))) _ (by
    rintro _ ⟨⟨ξ, u⟩, q, rfl⟩ z r c
    refine Dvd.dvd.trans ?_ (ev W z ξ u).symm.dvd
    by_cases d : (p : W) ∣ ∑ l, z (x (s (a l))) * ξ (s (b l))
    · exact (pow_dvd_pow_of_dvd d i).mul_right _
    have c' : (z.comp x).comp (w882505 t) = ξ.comp (w882505 t) := w144463 fun l => (congrArg z (w541791 l)).trans (congrFun c l)
    have g : ∀ (ξ : R →+* W) r, Ideal.quotientMap _ ξ (w581521.w568236.v011502 ξ) r = mk (w584435 p W) (ξ (s r)) := fun ξ r => by
      rw [← Ideal.quotientMap_mk (H := w581521.w568236.v011502 ξ), hs]
    refine (hF _ q z r ((el p _ R W _ w.1 h w368920 _ w.2.1.2 (Ideal.mem_span_singleton_self _) _ ((mk _).comp ξ) rfl).unique
      ⟨RingHom.ext fun r => ?_, c'⟩ ⟨rfl, rfl⟩)).mul_left _
    have := e2 _ (Ideal.quotientMap _ _ (w581521.w568236.v011502 (z.comp x))) (Ideal.quotientMap _ ξ (w581521.w568236.v011502 ξ))
      (Ideal.Quotient.ringHom_ext (by
        rw [RingHom.comp_assoc, RingHom.comp_assoc _ f, f2]
        exact congrArg (mk _).comp c')) (mk _ r)
    simp only [g _ (a _), g _ (b _), ← map_mul, ← map_sum] at this
    exact sub_eq_zero.1 (((w113031 w.2.1 w.2.2.1 d).map (mk _)).mul_right_eq_zero.1 this))
  rw [ev] at this
  refine (IsUnit.pow i (w324479 o.2 isUnit_one ?_)).dvd_mul_left.1 this
  simpa using w669836 (y.comp x) (a := ∑ l, s (a l) * s (b l) - 1) (mem_span_singleton.1 (Ideal.Quotient.eq.1 (by simpa [hs] using e1)))

variable {D : w063846} {𝒞 : D.v410370} [Fact p.Prime] {e : w579524 D 𝒞 p} {L N M : ℕ} {κ : w427199 D.n (w119390 p)}
theorem w958002 (a : w873598 e L) : w377851 p (w882505 a.t) := by
  obtain ⟨f, f1, f2⟩ := a.w368920
  have k : RingHom.ker (map (σ := Fin e.s.m) (Int.castRingHom (ZMod p))) = w584435 p _ := by
    rw [MvPolynomial.ker_map, ZMod.ker_intCastRingHom, Ideal.map_span, Set.image_singleton, map_natCast]
  exact ⟨f.comp (Ideal.Quotient.lift _ _ fun _ h => k.ge h), RingHom.Etale.stableUnderComposition _ f (.of_bijective
    ⟨RingHom.lift_injective_of_ker_le_ideal _ _ k.le, Ideal.Quotient.lift_surjective_of_surjective _ _
      (map_surjective _ (ZMod.ringHom_surjective _))⟩) f1, ringHom_ext' (RingHom.ext_int _ _) fun i =>
        (congrArg f (map_X _ i)).trans ((f2 i).trans (congrArg _ (eval₂Hom_X' _ _ i).symm))⟩
theorem w421416 {E₀} {a a' : w873598 e (3 * M)} (r : w816339 e E₀) (c : M.Coprime p) (h : a ∈ e.𝒜 _) (h' : a' ∈ e.𝒜 _) {j : e.W →+* A} {x x' Γ}
    (P : w760293 e N a a' κ j x x' Γ) (i : ℕ) (f) (k : ∀ α y ξ w005195 Γ', w038703 e N α y → w279396 e N a a' κ α y (e.ι.comp ξ) (e.ι.comp w005195) (Γ'.map e.ι) →
      (p : e.W) ^ i ∣ val e a a' (.id _) ξ w005195 Γ' f) : (p : A) ^ i ∣ val e a a' j x x' Γ f := P i f fun α y _ _ _ o t => by
  obtain ⟨-, ξ, w005195, _, _, _, _, -, rfl, rfl, -, rfl, -⟩ := w328107 r c h h' o t
  exact (w754871 e.ι (k α y _ _ _ o t)).trans (w820787 _ _ _ _ _ f).dvd
theorem w292812 (w : w460388) (el : w760503) (f670928 : w015664) (cl : w214240) (w910061 : w748115) (w022064 : w767177) (w368920 : w643475) (up : w989905) : w931461 :=
  w722487 w022064 <| w722487 w368920 <| w722487 up <| w220504 fun D 𝒞 p _ e _ h3 _ up _ w368920 _ ⟨E₀, w022064⟩ M w335936 a m O _ j φ ⟨o, _, _, k⟩ N a' m' c w871141 η g κ x _ x' Γ w628036 _ _ _ P i f h => by
  obtain ⟨U, x₀, t₀, u⟩ := v034729 w910061 (w788783 w e.toLoc) ⟨a'.w589363, a'.w619158⟩ (w958002 a')
  obtain ⟨y₀, w223984, rfl⟩ := u O j (x'.comp η) o.2
  obtain ⟨B, _, ι, ζ, h1, h2, h4, h5⟩ := w910061 p _ _ U.S η v387606 ⟨c.w589363, c.w619158⟩ (w368920 M w335936 c w871141 M w335936 a' m' η g 1 w028418 w628036) x₀ U.pad.1
  obtain ⟨y, ⟨rfl, rfl⟩, -⟩ := h5 O y₀ x' o.2 w223984.symm
  have ev : ∀ (T : Type) [CommRing T] (z : B →+* T) (ξ : a.R →+* T) (Δ : w427199 e.s.N T), (f.eval₂ (C.comp (ι.comp U.j)) (Sum.elim (X ∘ Sum.inl)
      (Sum.elim (C.comp ζ) fun l => (g⁻¹.1.map (C.comp ζ) * of fun r s => X (Sum.inr (r, s)) :
        w427199 e.s.N (MvPolynomial (a.R ⊕ Fin e.s.N × Fin e.s.N) B)) l.1 l.2))).eval₂ z (Sum.elim ξ fun l => Δ l.1 l.2) =
      val e a c (z.comp (ι.comp U.j)) ξ (z.comp ζ) (g⁻¹.1.map (z.comp ζ) * Δ) f := fun T _ z ξ Δ =>
    (hom_eval₂ f _ (eval₂Hom z _) _).trans (congrArg₂ f.eval₂ (RingHom.ext fun _ => eval₂Hom_C _ _ _) (funext (by
      rintro (_ | _ | _) <;> simp [Matrix.mul_apply])))
  have w136914 : ∀ (T : Type) [CommRing T] (z : c.R →+* T) (s : GL (Fin e.s.N) c.R) (Δ : w427199 e.s.N T), s⁻¹.1.map z * (s.1.map z * Δ) = Δ :=
    fun T _ z s Δ => by rw [← mul_assoc, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero z) (map_one z), one_mul]
  have := w530418 el f670928 cl (w788783 w e.toLoc) ⟨a'.w589363, a'.w619158⟩ (w958002 a') (U := U.up ι h1 h2) (x := ζ.comp η)
    (fun l => (DFunLike.congr_fun h4 _).trans (congrArg ι (t₀ l))) o k y (Sum.elim x fun l : Fin e.s.N × Fin e.s.N => (g.1.map (y.comp ζ) * Γ) l.1 l.2)
    {s | ∃ α r, ∃ (ξ : a.R →+* e.W) (Δ : w427199 e.s.N e.W), s.2 = Sum.elim ξ (fun l : Fin e.s.N × Fin e.s.N => Δ l.1 l.2) ∧ w038703 e N α r ∧
      w279396 e N a a' κ α r (e.ι.comp ξ) (e.ι.comp s.1) (Δ.map e.ι)} i (fun F q => by
      have := w421416 w022064 w335936 m m' P i (rename (Sum.elim (Sum.inr ∘ Sum.inl) (Sum.map id Sum.inr)) F) fun α r ξ w005195 Δ s t =>
        (q (w005195, _) ⟨α, r, ξ, Δ, rfl, s, t⟩).trans (dvd_of_eq (by
          rw [val, eval₂_rename]; exact congrArg (F.eval₂ _) (funext (by rintro (_ | _ | _) <;> rfl))))
      rw [val, eval₂_rename] at this
      exact this.trans (dvd_of_eq (congrArg (F.eval₂ _) (funext (by rintro (_ | _ | _) <;> rfl))))) _ (by
      rintro ⟨w005195, _⟩ ⟨α, r, ξ, Δ, rfl, s, t⟩ z q (rfl : _ = w005195)
      refine Dvd.dvd.trans (w547470 e.toLoc ?_) (ev _ z ξ Δ).symm.dvd
      obtain ⟨E, n⟩ := t.2.2.elim fun _ t => t.elim fun _ t => up _ a' m' c w871141 η g (e.ι.comp (z.comp ζ)) _ _ w628036 t.2.1
      rw [map_pow, map_natCast, w820787, show z.comp (ι.comp U.j) = _ from q]
      refine h α r _ _ _ s (w497020 h3 (dvd_mul_right _ _) w628036 n ?_)
      rwa [← w136914 _ (z.comp ζ) g⁻¹ Δ, Matrix.map_mul] at t)
  rwa [ev, w136914] at this

def w005411 : Prop := w632955 fun {_ _ p _} e _ => w175255 e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ (O : Type) [CommRing O] (j : e.W →+* O) x x' Γ,
  w590302 p O → (w584435 p O).IsMaximal → w760293 e N a a' κ j x x' Γ → w682678 e a j x
theorem w386636 (w : w460388) (el : w760503) (f670928 : w015664) (cl : w214240) (w910061 : w748115) (w410163 : w842124) (w022064 : w767177) (nb : w375998) : w005411 :=
  w722487 w022064 <| w722487 nb <| w220504 fun D 𝒞 p _ e _ h3 _ nb _ ⟨E₀, w022064⟩ M w335936 a m a' m' N κ O _ j x x' Γ o k P => by
  obtain ⟨U, x₀, t₀, u⟩ := v034729 w910061 (w788783 w e.toLoc) ⟨a.w589363, a.w619158⟩ (w958002 a)
  obtain ⟨y₀, rfl, rfl⟩ := u O j x o.2
  obtain ⟨V, π, y, h1, h2, rfl⟩ := v387518 (w788783 w e.toLoc) w410163 o.2 k.isPrime y₀
  rw [h1.w403562] at P ⊢
  by_contra n
  refine k.ne_top ((Ideal.eq_top_iff_one _).2 (mem_span_singleton.2 ?_))
  simpa using w530418 el f670928 cl (w788783 w e.toLoc) ⟨a.w589363, a.w619158⟩ (w958002 a) (x := π.comp x₀) (fun l => (congrArg π (t₀ l)).trans (h1.2 l)) o k y _
    {s | ∃ r E, a.w662836 (e.ι.comp s.1) r E} 1 (fun F q => w421416 w022064 w335936 m m' P 1 F fun α r ξ w005195 Δ _ ⟨_, _, E, _, t, _⟩ => q (ξ, _) ⟨r, E, t⟩) 1
    fun s ⟨r, E, t⟩ z q v => (n ⟨_, r, E, t, fun c d => by
      obtain ⟨b, hb⟩ := ((nb M w335936 a m).1 c d).2 V.S V.j (π.comp x₀) V.pad h2
      exact ⟨b, congrArg e.ι ((DFunLike.congr_fun q b).symm.trans ((congrArg z hb).trans (DFunLike.congr_fun v c))),
        (congrArg y hb).symm⟩⟩).elim
def w279018 : Prop := w632955 fun {_ _ p _} e _ => w175255 e fun a => ∀ (O : Type) [CommRing O] (j : e.W →+* O) φ x G k, w733712 p φ φ (RingHom.id O) →
  w682678 e a j x → w394300 e a φ x G → IsUnit (w644965 e.H e.μ G) → ∃ (J : w110935 e) (φ₀ : _) (I : w958087 a J φ₀ k) (T : Type) (_ : CommRing T) (ψ : T →+* T)
    (i : O →+* T) (z : J.S →+* T), w933418.Lift a φ₀ ∧ w219439 a J I.x ∧ w733712 p φ ψ i ∧ i.comp x = z.comp I.x ∧ i.comp j = z.comp J.j
theorem toj (w : w460388) (w410163 : w842124) (w694113 : w258687) (un : w494866) (nb : w375998) (hf : v691239) : w279018 :=
  w722487 nb <| w722487 hf <| w220504 fun D 𝒞 p _ e _ h3 _ hf _ nb M w335936 a m O _ j φ x G k o P F u => by
  obtain ⟨-, ⟨U, x₀, n₀, q⟩, nb⟩ := nb M w335936 a m
  obtain ⟨y, ⟨rfl, rfl⟩, -⟩ := q O j x o.1.2 P
  obtain ⟨φ₀, l, -⟩ := id F
  obtain ⟨V, π, h1, h2, -, -, h5⟩ := (w410163 p _ _ U (w788783 w e.toLoc)).2.2.2.2.1 (w644965 e.H e.μ ((e.Φ a φ₀).map x₀))
  obtain ⟨v, rfl, -⟩ := h5 O y o.1.2 (w303627 y ▸ hf _ a m O φ _ G φ₀ o.1 o.2.2.1 l F u)
  obtain ⟨J, I, π', ⟨t1, t2, w823203, w748634⟩, -⟩ := (nb V _ (n₀.pull h1)).2.2 φ₀ k l (h2.imp fun _ u => u.trans (w303627 π).symm)
  let := π'.toAlgebra
  have : Module.Finite V.S J.S := w823203
  have := o.2.1.isPrime
  obtain ⟨Q, -, w087246, w105579⟩ := Ideal.exists_ideal_over_prime_of_isIntegral ((w584435 p O).comap v) (⊥ : Ideal J.S) fun r h =>
    mem_span_singleton.2 (w669836 v (w748634 r ⟨0, (show π' r = 0 from h).trans (mul_zero _).symm⟩))
  obtain ⟨T, _, ψ, i, z, r1, r2, -⟩ := un.1 p _ _ O π' v387606 J.pad ((w694113 p _ _ V (w788783 w e.toLoc)).1 _ _ t1) φ v Q o w087246 w105579
  exact ⟨J, φ₀, I, T, _, ψ, i, z, l, t2 ▸ (n₀.pull h1).pull t1, r1, by rw [t2, ← RingHom.comp_assoc _ π', r2]; rfl,
    by rw [h1.w403562, ← t1.w403562, r2]; rfl⟩

end w581521.w556393
