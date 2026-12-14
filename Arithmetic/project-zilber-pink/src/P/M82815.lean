import P.M42472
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
theorem w861245 (h : w590302 p O) (q : (w584435 p O).IsMaximal) {a : O} (n : a ≠ 0) : ∃ c, a ∣ (p : O) ^ c := by
  obtain ⟨i, hi⟩ := not_forall.1 (mt (v750018 h) n)
  clear n
  induction i generalizing a with
  | zero => exact absurd (by simp) hi
  | succ i ih =>
    by_cases k : (p : O) ∣ a
    · obtain ⟨b, rfl⟩ := k
      exact (ih fun u => hi (pow_succ' (p : O) i ▸ mul_dvd_mul_left _ u)).elim fun c u => ⟨c + 1, pow_succ' (p : O) c ▸ mul_dvd_mul_left _ u⟩
    · exact ⟨0, (w113031 h q k).dvd⟩
variable (w : w371044 p W)
include w
theorem w692223 (w410163 : w258687) (un : w494866) {φ} (o : w733712 p φ φ (RingHom.id O)) (z : U.S →+* O) {ι : Type} (V : ι → w798693 p W m)
    (π : ∀ i, U.S →+* (V i).S) (h : ∀ i, w954675 U (V i) (π i) ∧ ∃ Q : Ideal (V i).S, Q.IsPrime ∧ Q.comap (π i) = (w584435 p O).comap z) (s : Finset ι) :
    ∃ (T : Type) (_ : CommRing T) (ψ : T →+* T) (j : O →+* T), w733712 p φ ψ j ∧ ∀ i ∈ s, ∃ y : (V i).S →+* T, y.comp (π i) = j.comp z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨O, _, φ, _, o, by simp⟩
  | insert i s _ ih =>
    obtain ⟨T, _, ψ, j, a, b⟩ := ih
    obtain ⟨c, Q, w087246, w105579⟩ := h i
    obtain ⟨T', _, χ, k, y, d, f, -⟩ := un.1 p _ _ T (π i) w.1 (V i).pad ((w410163 p W m U w).1 _ _ c) ψ (j.comp z) Q a.self w087246 (w105579.trans
      (le_antisymm (fun _ u => w581521.w568236.v011502 j u) fun r u => mem_span_singleton.2 (o.v609327 a _ (mem_span_singleton.1 u))))
    exact ⟨T', _, χ, _, a.comp d, (Finset.forall_mem_insert _ _ _).2 ⟨⟨y, f⟩, fun l u => (b l u).elim fun v e =>
      ⟨k.comp v, by rw [RingHom.comp_assoc, e, RingHom.comp_assoc]⟩⟩⟩
theorem w240283 (f670928 : w015664) (cl : w214240) {t : Fin m → R}
    (w368920 : ∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ w584435 p R, f.Etale ∧ ∀ i, f (X i) = mk _ (t i))
    (un : ∀ x x' : R →+* W, v974137 (w584435 p W) x x' → (∀ i, x' (t i) = x (t i)) → x' = x) {x : R →+* U.S} (k : ∀ i, x (t i) = U.t i) {κ : Type}
    (y : U.S →+* O) (pa : w590302 p O) (q : (w584435 p O).IsMaximal) (v : κ → O) (𝒪 : (R →+* W) → (κ → W) → Prop) (i : ℕ)
    (h : ∀ f : MvPolynomial (R ⊕ κ) W, (∀ ξ o, 𝒪 ξ o → (p : W) ^ i ∣ eval (Sum.elim ξ o) f) →
      (p : O) ^ i ∣ f.eval₂ (y.comp U.j) (Sum.elim (y.comp x) v)) (F : MvPolynomial κ U.S)
    (hF : ∀ z ∈ U.w380327, ∀ o, 𝒪 (z.comp x) o → (p : W) ^ i ∣ F.eval₂ z o) : (p : O) ^ i ∣ F.eval₂ y v := by
  obtain ⟨f, f1, f2⟩ := w368920
  obtain ⟨n, a, b, e1, e2⟩ := f670928 _ _ f f1
  obtain ⟨a, rfl⟩ := (Ideal.Quotient.mk_surjective (I := w584435 p R)).comp_left a
  obtain ⟨b, rfl⟩ := (Ideal.Quotient.mk_surjective (I := w584435 p R)).comp_left b
  have ev : ∀ {A : Type} [CommRing A] (z : U.S →+* A) (ξ : R →+* A) o, ((∑ l, C (x (a l)) * X (.inl (b l))) ^ i * rename Sum.inr F).eval₂ z
      (Sum.elim ξ o) = (∑ l, z (x (a l)) * ξ (b l)) ^ i * F.eval₂ z o := fun z ξ o => by
    simp [eval₂_mul, eval₂_pow, eval₂_sum, eval₂_rename]
  have := cl p W m U w (R ⊕ κ) O y (Sum.elim (y.comp x) v) {o | ∃ ξ o', 𝒪 ξ o' ∧ o = (ξ ∘ t, Sum.elim ξ o')} i q (fun g u => by
    have := h (rename (Sum.elim (Sum.inl ∘ t) id) g) fun ξ o r => by
      rw [eval_rename, show Sum.elim ξ o ∘ Sum.elim (Sum.inl ∘ t) id = Sum.elim (ξ ∘ t) (Sum.elim ξ o) from funext (by rintro (_ | _) <;> rfl)]
      exact u (ξ ∘ t, Sum.elim ξ o) ⟨ξ, o, r, rfl⟩
    rwa [eval₂_rename, show Sum.elim (y.comp x) v ∘ Sum.elim (Sum.inl ∘ t) id = Sum.elim (y ∘ U.t) (Sum.elim (y.comp x) v) from
      funext (by rintro (l | _); exacts [congrArg y (k l), rfl])] at this)
    ((∑ l, C (x (a l)) * X (.inl (b l))) ^ i * rename Sum.inr F) (by
      rintro _ ⟨ξ, o, r, rfl⟩ z s c
      have c : ∀ l, z (x (t l)) = ξ (t l) := fun l => (congrArg z (k l)).trans (congrFun c l)
      rw [ev]
      by_cases d : (p : W) ∣ ∑ l, z (x (a l)) * ξ (b l)
      · exact (pow_dvd_pow_of_dvd d i).mul_right _
      obtain rfl := un ξ (z.comp x) (fun g => (w.2.2.1.isPrime.mem_or_mem (Ideal.Quotient.eq_zero_iff_mem.1 (by
        simpa using e2 _ (w693447 (z.comp x)) (w693447 ξ) (ringHom_ext' (Subsingleton.elim _ _) fun l => by simp [f2, c]) (mk _ g)))).resolve_left
          fun u => d (mem_span_singleton.1 u)) c
      exact (hF z s o r).mul_left _)
  rw [ev] at this
  exact ((w324479 pa.2 isUnit_one (by simpa using w669836 (y.comp x) (w875217.1 (by simpa using e1 : mk _ (∑ l, a l * b l) = mk _ 1)))).pow
    i).dvd_mul_left.1 this
end

variable {p : ℕ} {D : w063846} {𝒞 : D.v410370} [Fact p.Prime] {e : w579524 D 𝒞 p} {N M : ℕ} {O : Type} [CommRing O] {a a' : w873598 e (3 * M)}
  {κ : w427199 D.n (w119390 p)}
theorem w021432 {E₀} (r : w816339 e E₀) (c : M.Coprime p) (m : a ∈ e.𝒜 _) (m' : a' ∈ e.𝒜 _) {j : e.W →+* O} {x x' Γ} (h : w760293 e N a a' κ j x x' Γ)
    (i : ℕ) (f) (k : ∀ ξ w005195 Γ', w754265 N a' κ ξ w005195 Γ' → (p : e.W) ^ i ∣ val e a a' (.id _) ξ w005195 Γ' f) : (p : O) ^ i ∣ val e a a' j x x' Γ f :=
  h i f fun α y _ _ _ o t => by
    obtain ⟨-, ξ, w005195, _, _, _, _, -, rfl, rfl, -, rfl, -⟩ := w328107 r c m m' o t
    have := w754871 e.ι (k ξ w005195 _ ⟨α, y, o, t⟩)
    rwa [w820787, RingHom.comp_id] at this
theorem w366469 {ξ w005195 Γ} (h : w754265 N a' κ ξ w005195 Γ) : w760293 e N a a' κ (.id _) ξ w005195 Γ := fun i f k => h.elim fun α h => h.elim fun y h =>
  w547470 _ (by rw [w820787, map_pow, map_natCast]; exact k α y _ _ _ h.1 h.2)
theorem w249472 (w : w460388) (m : a ∈ e.𝒜 _) (x x' : a.R →+* e.W) (h : v974137 (w584435 p e.W) x x') (k : ∀ i, x' (a.t i) = x (a.t i)) : x' = x :=
  (w990750.w305302 e m).elim fun _ l => ((w990750.w219399 e m l).w368920 _ _ (w788783 w e.toLoc).2.1.2 (Ideal.mem_span_singleton_self _) x _
    fun i => w990750.w233179 x (a.t i)).unique ⟨h, k⟩ ⟨w990750.w233179 x, fun _ => rfl⟩
def w005411 : Prop := w632955 fun {_ _ p _} e _ => w175255 e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ (O : Type) [CommRing O] (j : e.W →+* O) x x' Γ, w590302 p O →
  (w584435 p O).IsMaximal → w760293 e N a a' κ j x x' Γ → w682678 e a' j x'
theorem w386636 (w : w460388) (f670928 : w015664) (cl : w214240) (w910061 : w748115) (w410163 : w842124) (nb : w375998) (w022064 : w767177) : w005411 := w722487 nb <| w722487 w022064 <|
    w220504 fun D _ p _ e _ h3 _ ⟨E₀, w022064⟩ _ nb M c a m a' m' N κ O _ j x x' Γ pa q h => by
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
      · exact (congrArg z' hg).symm.trans (DFunLike.congr_fun ((c2 l).1.w403562 z') g).symm
def v532899 : Prop := w632955 fun {D _ p _} e _ => w175255 e fun {L} a => ∀ a₁ ∈ e.𝒜 L, ∀ a₂ ∈ e.𝒜 L, ∀ N, ∀ κ₁ ∈ w784683 D p 3, ∀ κ₂ ∈ w784683 D p 3,
  ∀ (U : w110935 e) x x₂ Γ, w417289 a N a₂ κ₂ U x x₂ Γ → ∀ z ∈ U.w380327, ∀ x₁ Γ₁ g, IsUnit g → Γ.map z = g * Γ₁ → w754265 N a₁ κ₁ (z.comp x) x₁ Γ₁ →
    w760293 e 0 a₁ a₂ (κ₂ * κ₁⁻¹) (.id _) x₁ (z.comp x₂) g
theorem v873229 (w357546 : w610366) (on : w018890) : v532899 := w722487 w357546 <| w722487 on <|
    w220504 fun D C p _ e _ h3 _ on _ w357546 M w335936 a m a₁ m₁ a₂ m₂ N κ₁ k₁ κ₂ k₂ U x x₂ Γ F₂ z s x₁ Γ₁ g u eg ⟨α, y, o, t⟩ => by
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
    exact (one_smul _ _).trans this

end w581521.w556393.w579530
