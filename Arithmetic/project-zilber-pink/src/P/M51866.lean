import P.M89595
import P.M86607
import P.M43434
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w556393
open Matrix w380013 w380013.K w380013.A w380013.w559729 MvPolynomial
open Lie (v298013)
open w933418 (w940399 v159054 v083616 Over w846758)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk mk_surjective)
variable {p m : ℕ} {R A B W O κ' : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing W] [CommRing O]
variable {D : w063846} {𝒞 : D.v410370} [Fact p.Prime] {e : w579524 D 𝒞 p} {L N M : ℕ} {κ : w427199 D.n (w119390 p)}
theorem w130814 (w : w460388) (el : w760503) (f670928 : w015664) (cl : w214240) (w910061 : w748115) (w022064 : w526299) (w368920 : w324003) (up : w818735) : w899183 := w581521.w380013.w786381.up (
  w400162 w022064 <| w400162 w368920 <| w400162 up <| w844077 fun D 𝒞 p _ e _ h3 _ up _ w368920 _ ⟨E₀, w022064⟩ M w335936 a m O _ j φ ⟨o, _, _, k⟩ N a' m' c w871141 η g κ x _ x' Γ w628036 _ _ _ P i f h => by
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
  rwa [ev, w136914] at this)
def w746596 : Prop := w786381 (w185926 := (w399838.Y.v836415 8)) (Sₜ := w399838.Y.w632472.top) fun {_ _ p _} e _ => w175255 e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ (O : Type) [CommRing O] (j : e.W →+* O) x x' Γ,
  w590302 p O → (w584435 p O).IsMaximal → w760293 e N a a' κ j x x' Γ → w682678 e a j x
theorem w029043 (w : w460388) (el : w760503) (f670928 : w015664) (cl : w214240) (w910061 : w748115) (w410163 : w842124) (w022064 : w526299) (nb : w976151) : w746596 := w581521.w380013.w786381.up (
  w400162 w022064 <| w400162 nb <| w844077 fun D 𝒞 p _ e _ h3 _ nb _ ⟨E₀, w022064⟩ M w335936 a m a' m' N κ O _ j x x' Γ o k P => by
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
        (congrArg y hb).symm⟩⟩).elim)
def w973496 : Prop := w786381 (w185926 := (w399838.Y.v836415 8)) (Sₜ := w399838.Y.w632472.top) fun {_ _ p _} e _ => w175255 e fun a => ∀ (O : Type) [CommRing O] (j : e.W →+* O) φ x G k, w733712 p φ φ (RingHom.id O) →
  w682678 e a j x → w394300 e a φ x G → IsUnit (w644965 e.H e.μ G) → ∃ (J : w110935 e) (φ₀ : _) (I : w958087 a J φ₀ k) (T : Type) (_ : CommRing T) (ψ : T →+* T)
    (i : O →+* T) (z : J.S →+* T), w933418.Lift a φ₀ ∧ w219439 a J I.x ∧ w733712 p φ ψ i ∧ i.comp x = z.comp I.x ∧ i.comp j = z.comp J.j
theorem w135720 (w : w460388) (w410163 : w842124) (w694113 : w258687) (un : w494866) (nb : w976151) (hf : w915090) : w973496 := w581521.w380013.w786381.up (
  w400162 nb <| w400162 hf <| w844077 fun D 𝒞 p _ e _ h3 _ hf _ nb M w335936 a m O _ j φ x G k o P F u => by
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
    by rw [h1.w403562, ← t1.w403562, r2]; rfl⟩)
end w581521.w556393
