import P.M82815
import P.M86607
import P.M93128
import P.M09274
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w579530
open Matrix w380013 w380013.K w380013.A w380013.w559729 w063846 MvPolynomial
open Lie (v298013)
open w933418 (w940399 v159054 v083616)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk)
section
variable {p m : ℕ} {R O W : Type} [CommRing R] [CommRing O] [CommRing W] {U : w798693 p W m}
variable (w : w371044 p W)
include w
end
variable {p : ℕ} {D : w063846} {𝒞 : D.v410370} [Fact p.Prime] {e : w579524 D 𝒞 p} {N M : ℕ} {O : Type} [CommRing O] {a a' : w873598 e (3 * M)}
  {κ : w427199 D.n (w119390 p)}
def w746596 : Prop := w786381 (w185926 := (w399838.Y.v836415 8)) (Sₜ := w399838.Y.w632472.top) fun {_ _ p _} e _ => w175255 e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ (O : Type) [CommRing O] (j : e.W →+* O) x x' Γ, w590302 p O →
  (w584435 p O).IsMaximal → w760293 e N a a' κ j x x' Γ → w682678 e a' j x'
theorem w029043 (w : w460388) (f670928 : w015664) (cl : w214240) (w910061 : w748115) (w410163 : w842124) (nb : w976151) (w022064 : w526299) : w746596 := w581521.w380013.w786381.up ( w400162 nb <| w400162 w022064 <|
    w844077 fun D _ p _ e _ h3 _ ⟨E₀, w022064⟩ _ nb M c a m a' m' N κ O _ j x x' Γ pa q h => by
  have w788783 := w788783 w e.toLoc
  obtain ⟨B, _, i, y, w747348, w583709, w462446, w810668⟩ := w910061 p _ a'.R (MvPolynomial (Fin e.s.m) e.W) _ v387606 ⟨a'.w589363, a'.w619158⟩ (w278648 a'.w368920)
    (MvPolynomial.map (Int.castRingHom _)) (IsRegular.of_ne_zero fun z => w788783.2.1.1.ne_zero (C_eq_zero.1 ((map_natCast C p).trans z)))
  let U : w110935 e := ⟨B, i.comp C, fun l => i (X l), w747348, by
    rwa [show eval₂Hom (i.comp C) (fun l => i (X l)) = i from ringHom_ext (by simp) (by simp)]⟩
  obtain ⟨z, ⟨w617143, rfl⟩, -⟩ := w810668 O (eval₂Hom j fun l => x' (a'.t l)) x' pa.2 (ringHom_ext' (Subsingleton.elim _ _) (by simp))
  obtain rfl : z.comp U.j = j := RingHom.ext fun r => (DFunLike.congr_fun w617143 _).trans (eval₂Hom_C _ _ r)
  obtain ⟨s, ε, V, π, c1, c2⟩ := w378500 w788783 w410163 U
  obtain ⟨l, u⟩ := c1 O z pa q
  by_contra n
  refine q.ne_top (Ideal.eq_top_of_isUnit_mem _ (mem_span_singleton.2 ?_) u)
  simpa using w240283 w788783 f670928 cl a'.w368920 (w249472 w m') (U := U) (x := y) (fun l => by simpa using DFunLike.congr_fun w462446 (X l)) z pa q Empty.elim
    (fun w005195 _ => ∃ ξ Γ', w754265 (a := a) N a' κ ξ w005195 Γ') 1 (fun f k => by
      have := w021432 w022064 c m m' h 1 (rename (Sum.elim (.inr ∘ .inl) Empty.elim) f) fun ξ w005195 Γ' o => by
        rw [val, eval₂_rename, Sum.comp_elim]; exact k w005195 _ ⟨ξ, Γ', o⟩
      rwa [val, eval₂_rename, Sum.comp_elim, Subsingleton.elim (_ ∘ Empty.elim) Empty.elim] at this) (C (ε l)) fun v v0 _ ⟨_, _, _, _, _, t⟩ => by
      rw [eval₂_C, pow_one]
      by_contra d
      obtain ⟨v', rfl⟩ := (c2 l).2.2 _ v w788783.2.1.2 (w113031 w788783.2.1 w788783.2.2.1 d)
      obtain ⟨z', rfl⟩ := (c2 l).2.2 _ z pa.2 u
      obtain ⟨-, -, E, E', -, o, -⟩ := t
      refine n ⟨_, _, _, o, fun r k => (((nb M c a' m').1 r k).2 _ (V l).j ((π l).comp y) (V l).pad (c2 l).2.1).imp fun g hg => ⟨?_, ?_⟩⟩
      · exact congrArg e.ι ((DFunLike.congr_fun (((c2 l).1.w403562 v').symm.trans v0) g).symm.trans (congrArg v' hg))
      · exact (congrArg z' hg).symm.trans (DFunLike.congr_fun ((c2 l).1.w403562 z') g).symm)
def w551205 : Prop := w786381 (w185926 := (w399838.Y.v836415 27)) (Sₜ := w399838.Y.w632472.top) fun {D _ p _} e _ => w175255 e fun {L} a => ∀ a₁ ∈ e.𝒜 L, ∀ a₂ ∈ e.𝒜 L, ∀ N, ∀ κ₁ ∈ w784683 D p 3, ∀ κ₂ ∈ w784683 D p 3,
  ∀ (U : w110935 e) x x₂ Γ, w417289 a N a₂ κ₂ U x x₂ Γ → ∀ z ∈ U.w380327, ∀ x₁ Γ₁ g, IsUnit g → Γ.map z = g * Γ₁ → w754265 N a₁ κ₁ (z.comp x) x₁ Γ₁ →
    w760293 e 0 a₁ a₂ (κ₂ * κ₁⁻¹) (.id _) x₁ (z.comp x₂) g
theorem w361029 (w357546 : w153586) (on : w918227) : w551205 := w581521.w380013.w786381.up ( w400162 w357546 <| w400162 on <|
    w844077 fun D C p _ e _ h3 _ on _ w357546 M w335936 a m a₁ m₁ a₂ m₂ N κ₁ k₁ κ₂ k₂ U x x₂ Γ F₂ z s x₁ Γ₁ g u eg ⟨α, y, o, t⟩ => by
  obtain ⟨α₂, y₂, -, t₂⟩ := (w357546 M w335936 a m a₂ m₂ N κ₂ U x x₂ _ F₂).2.2.2.2.1 _ (w694380 s)
  obtain ⟨d, β, β', τ, h, cd, hb, hb', rfl, w802905, -, -, -, w225275⟩ := id o
  obtain ⟨t1, t2, E, E₁, v, v₁, w₁⟩ := id t
  obtain ⟨γ₀, -, t₂⟩ := w647257 (fun _ => w367226 k₂) t₂ v
  obtain ⟨-, s2, E', E₂, v', v₂, w₂⟩ := id t₂
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  rw [w823089 h3 l v' v, RingHom.coe_comp, ← Matrix.map_map, eg, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, ← w₁, Matrix.mul_smul,
    ← Matrix.mul_assoc] at w₂
  replace w₂ := smul_right_injective _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))) w₂
  obtain ⟨γ, k, q⟩ := (on N β ⟨d, cd, hb⟩).2 _ _ ((on N β ⟨d, cd, hb⟩).1 α o t1 (w410531 l k₁ t))
    ⟨w410531 l k₂ t₂, M, w335936, a, m, a₂, m₂, U, x, x₂, _, F₂.v694194 (w125699 s2), z, s, w676120 (w125699 s2) t₂⟩
    M w335936 a₁ m₁ M w335936 a₂ m₂ _ _ E₁ E₂ _ v₁ v₂ (u.map e.ι.mapMatrix) w₂
  rw [q] at s2 v₂ w₂
  rw [w354353, w154042 w802905 w225275] at v₂
  refine w366469 ⟨w430843 γ, _, w412024 cd hb' k, w316940 k, ?_, E₁, E₂, w154042 w802905 w225275 ▸ v₁, v₂, ?_⟩
  · have := w003214 (w396064.1 k₁.2.2) (w917721 (w769196 (fun _ => w719297 γ) (w125699 t2)) (w439922 (p := p) (w430843 γ) α ▸ s2))
    rwa [mul_assoc, w282462 h3 k₁.1, mul_one] at this
  · have := congrArg (fun x : w387038 e => x * v083616 α⁻¹) w₂
    simp only [w728465, Matrix.mul_assoc, w233892 t1, Matrix.mul_one] at this
    exact (one_smul _ _).trans this)
end w581521.w556393.w579530
