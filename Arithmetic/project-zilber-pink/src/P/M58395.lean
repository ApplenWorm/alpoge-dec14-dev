import P.M34195
import P.M35742
import P.M53712

set_option autoImplicit false
noncomputable section
namespace w581521.w167885.w864864
open Matrix MvPolynomial NumberField w581521.w933418 w128585
open Subring (inclusion closure)
variable {D : w063846} {C : D.v410370} {s : v088177} {K : w559729} {W : w128585 D C s K} {y y' : w295602 D.n ℝ} {a b : W.F} {S S' T : Subring W.F}
  {O : Subring ℂ} {M M' d p l N : ℕ} {α : w427199 D.n ℚ} {i : Fin (C.r 3)} {j j' : Fin W.n} {σ : ℂ ≃+* ℂ} {u : ℕ → w427199 D.n ℤ}
  {Ψ : W.F ≃+* W.F} {V : ValuationSubring ℂ} {v : v921748 p} {H : w692049.w555103 s.N l}
section
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
theorem w993818 {f : R →+* R'} {g : R' →+* R''} (a : f.Etale) (b : g.Etale) : (g.comp f).Etale :=
  RingHom.Etale.stableUnderComposition f g a b
theorem v750018 (h : IsHausdorff (Ideal.span {(p : R)}) R) {a : R} (f : ∀ k, (p : R) ^ k ∣ a) : a = 0 := h.haus a fun k => by
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact f k
theorem v187437 {n : ℕ} {P : w704916.w544874 R s.N n} {𝒬} {φ : R →+* R'} {g} (h : w704916.v463352 P 𝒬 φ g) (η : R' →+* R'') :
    w704916.v463352 P 𝒬 (η.comp φ) (g.map η) := by
  refine ⟨⟨h.1.1.map η.mapMatrix, fun x => (w704916.P.w410337 (c' := fun i => (s.L.c i).map Int.cast) h.1.2.1 η x).trans ?_, ?_⟩, fun Q m => ?_⟩
  · congr 1; ext; simp [w704916.v654344, ad, Matrix.sum_apply]
  · have := congrArg (·.map η) h.1.2.2
    simp only [Matrix.map_mul, w704916.P.w526196, w704916.w544874.ad, w704916.P.w100215] at this
    exact this
  · rw [← MvPolynomial.map_map, ← h.2 Q m, w704916.w582664, w704916.w582664, eval₂_comp_left]
    congr 1
    · exact Subsingleton.elim _ _
    · funext i; simp [mulVec, dotProduct]
theorem w569985 {n : ℕ} {P : w704916.w544874 R N n} (ok : P.v364617) (u : IsUnit (2 : R)) : ∃ r : Matrix (Fin N) (Fin n) R, P.l * r = 1 := by
  have hh : w704916.v654344 P.c P.h *ᵥ P.h = 0 := funext fun k => u.mul_right_eq_zero.1 (by
    have e : (w704916.v654344 P.c P.h *ᵥ P.h) k = ∑ j, ∑ i, P.h i * P.c i k j * P.h j := by
      simp [w704916.v654344, mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
    rw [two_mul, e]
    nth_rw 1 [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [ok.lie.1 i j k]; ring)
  have w168457 : P.l *ᵥ P.h = 0 := by rw [← neg_eq_zero, ← neg_mulVec, ← ok.w779923.2, ← mulVec_mulVec, hh, mulVec_zero]
  refine ⟨of fun a i => P.d i (P.h a) - (P.Γ i *ᵥ P.h) a, Matrix.ext fun b i => ?_⟩
  have k : (P.d i ∘ P.l b + P.l b ᵥ* P.Γ i) ⬝ᵥ P.h = _ := ok.w076561 i b
  have e := congrArg (P.d i) (congrFun w168457 b)
  rw [add_dotProduct, ← dotProduct_mulVec] at k
  simp only [mulVec, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, Pi.zero_apply, map_zero,
    Function.comp_apply, mul_comm (P.h _) (P.d i _)] at e k
  simp only [Matrix.mul_apply, of_apply, mul_sub, Finset.sum_sub_distrib, mulVec, dotProduct, one_apply, eq_comm (a := b)]
  split_ifs at k ⊢ <;> linear_combination e - k
end
def e721402 (S : Subring W.F) (f : W.F →+* W.F) : S ≃+* S.map f := S.equivMapOfInjective f f.injective
theorem w782837 {f : W.F →+* W.F} (a : S.map f) : f ((e721402 S f).symm a) = a := congrArg Subtype.val ((e721402 S f).apply_symm_apply a)
theorem w615368 {f : W.F →+* W.F} {φ : S →+* T} (h : ∀ a, (φ a).1 = f a) (e : S.map f ≤ T) (t : φ.Etale) : (inclusion e).Etale := by
  rw [show inclusion e = φ.comp (e721402 S f).symm.toRingHom from RingHom.ext fun a => Subtype.ext ((h _).trans (w782837 a)).symm]
  exact w993818 (.of_bijective (e721402 S f).symm.bijective) t

theorem w132424 {n : ℕ} {a b c : w427199 n ℤ} (h : w217210 M (a * b) 1) (h' : w217210 M (b * c) 1) : w217210 M a c := by
  have := w917721 (w125699 (w204442 (w608540 (A := a)) h')) (mul_assoc a b c ▸ w204442 h (w608540 (A := c)))
  rwa [mul_one, one_mul] at this
theorem w104479 (h : C.w180751 σ y y' u) (m : 0 < M) : ∃ u', C.w180751 σ.symm y' y u' ∧ w217210 M (u' M * u M) 1 ∧ w217210 M (u M * u' M) 1 := by
  obtain ⟨u', a, b⟩ := C.inv _ _ _ _ h
  obtain ⟨w, -, c⟩ := C.inv _ _ _ _ a
  exact ⟨u', a, b M m, w917721 (w204442 (w125699 (w132424 (c M m) (b M m))) w608540) (c M m)⟩
theorem w202733 (w754151 : w397094) (k : w940399 D D d α) (h : C.w180751 σ y y' u) (e : M' * d ^ 2 ∣ M) (L : w143928 M') (m : 0 < M) (c : w217210 M (u M) 1) :
    ∃ u', C.w180751 σ (v159054 α y) (v159054 α y') u' ∧ w502244 u u' α α ∧ w217210 M' (u' M') 1 := by
  obtain ⟨B, hB⟩ := (w991203.1 k).2.2.2.2.1
  have := w204442 (w608540 (A := B)) (w125699 (w917721 (w668018 h m e) (w825642 e c)))
  exact (w754151 D C σ d α y y' u k h).2.2 α B B 1 M' k hB hB L w608540 (by rwa [one_mul, ← mul_one B, mul_assoc, one_mul])
theorem w556321 (c : w340002) : IsAlgebraic ℚ c.1 := mem_algebraicClosure_iff.1 c.2
theorem w239863 (h : v821721 V σ) : v821721 V σ.symm := fun x a => by
  rw [← h (σ.symm x) (a.algHom σ.symm.toRingHom.toRatAlgHom), σ.apply_symm_apply]
theorem w116623 {τ} (h : v821721 V σ) (h' : v821721 V τ) : v821721 V (σ.trans τ) := fun x a =>
  (h' _ (a.algHom σ.toRingHom.toRatAlgHom)).trans (h x a)
variable (W σ M) in
def w682062 : Subring W.F := ⨅ (Ψ : W.F ≃+* W.F) (_ : ∃ y y' u, C.w180751 σ y y' u ∧ w217210 M (u M) 1 ∧ W.w696799 σ u Ψ), Ψ.toRingHom.eqLocus (.id _)
theorem w890169 : a ∈ w682062 W M σ ↔ ∀ Ψ y y' u, C.w180751 σ y y' u → w217210 M (u M) 1 → W.w696799 σ u Ψ → Ψ a = a := by
  simp only [w682062, Subring.mem_iInf, forall_exists_index, and_imp]; rfl
theorem w181705 (h : a ∈ w682062 W M σ) : a⁻¹ ∈ w682062 W M σ := w890169.2 fun Ψ y y' u b c e => by rw [map_inv₀, w890169.1 h Ψ y y' u b c e]
theorem approx (P : W.w022746 N v) (k : ℕ) : ∀ a ∈ K, a ∈ v.V → ∃ z : ℤ, (a - z) / p ^ k ∈ v.V := by
  induction k with
  | zero => exact fun a _ h => ⟨0, by simpa using h⟩
  | succ k ih =>
    intro a m h
    obtain ⟨z, e⟩ := P.pr.2.2.2 a m h
    obtain ⟨w, e⟩ := ih _ (div_mem (sub_mem m (intCast_mem _ z)) (natCast_mem _ p)) e
    have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 P.pr.1.ne_zero
    exact ⟨z + p * w, by convert e using 1; push_cast; field_simp; ring⟩
theorem w099386 (o : W.v522024 O M i S) (ST : S ≤ T) (w177507 : T ≤ W.v080436 M) (w778375 : b ∈ W.v080436 M) (w586492 : b ≠ 0) (w015617 : b ∈ W.w473227 (S ⊔ w220534 W.F O))
    (gi : b⁻¹ ∈ W.w473227 (T ⊔ w220534 W.F O)) (hT : ∀ U, W.w473227 (S ⊔ w220534 W.F O) ≤ U → b⁻¹ ∈ U → T ≤ U) : W.v522024 O M i T := by
  obtain ⟨L, -, h, hL, h0, hi, hn⟩ := o
  have hI : h ∈ W.w473227 (W.Z O i) := let ⟨n, e⟩ := hn 1 (one_mem _); w993411.2 (.of_pow n.succ_pos (w993411.1 (mul_one (h ^ _) ▸ e)))
  have w079641 := w137668 hI (sup_le (fun a m => let ⟨n, e⟩ := hn a m; ⟨n + 1, e⟩) ((le_sup_left.trans w708049).trans (w151181 hI)))
  obtain ⟨m, hm⟩ := w079641 w015617
  have h1 := mul_mem hI hm
  have hi' := w768119 (sup_le_sup_right ST _) hi
  refine ⟨L, w177507, _, mul_mem hL (mul_mem (pow_mem hL m) w778375), mul_ne_zero h0 (mul_ne_zero (pow_ne_zero _ h0) w586492), by
    rw [mul_inv, mul_inv, ← inv_pow]; exact mul_mem hi' (mul_mem (pow_mem hi' m) gi), fun a t => ?_⟩
  obtain ⟨n, e⟩ := hT (w661122 _ _ h1) (w079641.trans (w141192 hI h0 (w151181 h1) ⟨1, by rwa [pow_one, mul_comm, inv_mul_cancel_left₀ h0]⟩))
    ⟨1, by rw [pow_one, ← mul_assoc, mul_inv_cancel_right₀ w586492]; exact mul_mem hI (pow_mem hI m)⟩ t
  exact ⟨n, by rw [pow_succ', mul_assoc]; exact mul_mem h1 e⟩
theorem v959090 (e : W.F →+* W.F) (c : ∀ a ∈ w220534 W.F O, e a ∈ w220534 W.F O) (f : ∀ i l, e (W.f i l) = W.f i l) (h : a ∈ W.w473227 (W.Z O i)) :
    e a ∈ W.w473227 (W.Z O i) := w549229 e (w319990 (S := (W.w473227 (W.Z O i)).comap e) (fun a m => w708049 (le_sup_left (a := w220534 _ _) (c a m)))
      fun l => Subring.mem_comap.2 (w708049 ((f i l).symm ▸ w706542 l))) h
theorem w228468 (t : W.w696799 σ u Ψ) (h : v821721 V σ) : ∀ a ∈ w220534 W.F V.toSubring, Ψ a ∈ w220534 W.F V.toSubring ∧ Ψ.symm a ∈ w220534 W.F V.toSubring := by
  intro a n
  obtain ⟨c, m, rfl⟩ := w411931.1 n
  refine ⟨t.cs c (v728589 σ c) rfl ▸ w320738 ((h _ (w556321 c)).2 m), ?_⟩
  rw [← t.cs (v728589 σ.symm c) c (σ.apply_symm_apply _).symm, Ψ.symm_apply_apply]
  exact w320738 ((w239863 h _ (w556321 c)).2 m)

variable (A : W.w706838 H N)
include A
theorem w135790 {a : ℂ} (h : a ∈ K) : IsAlgebraic ℚ a := have := A.fin.1; (Algebra.IsAlgebraic.isAlgebraic (⟨a, h⟩ : K)).algHom K.val
theorem w545617 (P : W.w022746 N v) (h : v821721 v.V σ) : v050344 K σ := by
  have : ∀ a ∈ K, a ∈ v.V → σ a = a := fun a m n => sub_eq_zero.1 (congrArg Subtype.val (v750018 (R := v.V) (p := p) P.pr.2.2.1.toIsHausdorff
    (a := ⟨_, sub_mem ((h _ (w135790 A m)).2 n) n⟩) fun k => by
      obtain ⟨z, e⟩ := approx P k a m n
      have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 P.pr.1.ne_zero
      exact ⟨⟨_, sub_mem ((h _ (w135790 A (div_mem (sub_mem m (intCast_mem _ z)) (pow_mem (natCast_mem _ p) k)))).2 e) e⟩,
        Subtype.ext (by simp; field_simp; ring)⟩))
  exact fun a m => (v.V.mem_or_inv_mem a).elim (this a m) fun n => inv_injective ((map_inv₀ σ a).symm.trans (this _ (inv_mem m) n))
theorem w330311 (e : W.S j ≤ S) (h : W.v869863 S σ) : v050344 K σ := fun a m => by
  have := A.fin.1
  have : NumberField K := {}
  have q : ∀ b : 𝓞 K, σ (b : K) = (b : K) := fun b => let ⟨c, x, _, z⟩ := A.w927159 b; x ▸ h c (z ▸ e (A.w011437 b))
  obtain ⟨b, c, -, x⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (⟨a, m⟩ : K)
  rw [show a = ((b : K) : ℂ) / (c : K) from (congrArg Subtype.val x).symm, map_div₀, q, q]
theorem w575726 (h : v050344 K σ) (m : y ∈ D.X) : ∃ y' u, C.w180751 σ y y' u ∧ w217210 3 (u 3) 1 := (C.ex 3 σ w218894.1 w218894.2 (h _ A.fin.2.1)).1 y m
theorem w329774 (h : v050344 K σ) (t : W.w696799 σ u Ψ) (a : 𝓞 K) : Ψ (W.κ a) = W.κ a := by
  obtain ⟨c, x, -, z⟩ := A.w927159 a
  rw [z]; exact t.cs c c (by rw [x, h _ (a : K).2])
theorem w975370 (h : v050344 K σ) (t : W.w696799 σ u Ψ) : W.S j ≤ Ψ.toRingHom.eqLocus (.id _) :=
  A.w842204.2 ⟨⟨w329774 A h t, t.fx _⟩, (map_inv₀ Ψ _).trans (congrArg _ (map_natCast Ψ N)), (map_inv₀ Ψ _).trans (congrArg _
    (v132512 (S := Ψ.toRingHom.eqLocus (.id _)) (w329774 A h t) (t.fx _) _))⟩
theorem w237743 (h : v050344 K σ) (L : w143928 M) (m : a ∈ W.v080436 M) (r : a ∈ w682062 W M σ) : W.w773707 σ M 1 a a := fun y y' u z k c e => by
  obtain ⟨Ψ, t⟩ := A.act σ y y' u h k
  have := (t.lv M L a).2 m y y' u z k w608540 e
  rwa [w890169.1 r Ψ y y' u k c t] at this
theorem w055819 (L : w143928 M) (m : a ∈ W.v080436 M) (r : W.w773707 σ M 1 a a) : a ∈ w682062 W M σ := w890169.2 fun Ψ y y' u k c t => by
  obtain ⟨b, rfl⟩ := Ψ.surjective a
  refine congrArg Ψ (A.ext' ∅ fun x z z' _ e e' => ?_)
  obtain ⟨x', w, k', c'⟩ := w178232 k L.1 L.2 e.1
  exact σ.injective ((r x x' w z k' (w917721 c' c) e).v584265 ((t.lv M L b).2 ((t.lv M L b).1.1 m) x x' w z' k' c' e'))
variable (P : W.w022746 N v)
include P
theorem w529922 (e : W.S j ≤ S) (h : W.v869863 S σ ∨ v821721 v.V σ) : v050344 K σ := h.elim (w330311 A e) (w545617 A P)
theorem w687194 (r : W.v031281 v.V M j S) (ST : S ≤ T) (w368920 : (inclusion ST).Etale) (o : W.v522024 v.V.toSubring M (W.i j) T)
    (g : ∀ σ, W.v869863 T σ ∨ v821721 v.V σ → S ≤ w682062 W M σ → T ≤ w682062 W M σ) : W.v031281 v.V M j T :=
  ⟨r.le.trans ST, w993818 r.w368920 w368920, r.full.trans (sup_le_sup_right ST _), o, fun σ => ⟨fun h => (r.w609940 σ).1 fun c m => h c (ST m),
    fun h _ m => w237743 A (w529922 A P (r.le.trans ST) h) o.1 (o.2.1 m) (g σ h (fun a n => w055819 A o.1 (r.w955998.2.1 n)
      ((r.w609940 σ).2 (h.imp_left fun h c m => h c (ST m)) a n)) m)⟩⟩
theorem w589990 (r : W.v031281 v.V M j S) (m : b ∈ S) (n : b ≠ 0) : W.v031281 v.V M j (w661122 S b m) :=
  w687194 A P r (w151181 m) (w907203 m n rfl _) (w099386 r.w955998 (w151181 m) (w141192 m n r.w955998.2.1 (w804615 (r.w955998.2.1 m))) (r.w955998.2.1 m) n
    (w708049 (le_sup_left (a := S) m)) (w708049 (le_sup_left (a := w661122 S b m) (w116771 m))) fun _ e i => w141192 m n ((le_sup_left.trans w708049).trans e) i)
    fun _ _ e => w141192 m n e (w181705 (e m))
omit A in
theorem w541989 : v.V.valuation N = 1 := by
  obtain ⟨a, b, e⟩ := Nat.Coprime.cast (R := v.V) ((Nat.Prime.coprime_iff_not_dvd P.pr.1).2 fun h => P.pr.2.1 (h.mul_left 3))
  exact (v.V.valuation_eq_one_iff N).1 (isUnit_of_mul_isUnit_right ((IsLocalRing.isUnit_or_isUnit_of_add_one e).resolve_left
    fun h => v.lt.ne ((v.V.valuation_eq_one_iff p).1 (isUnit_of_mul_isUnit_right h))))
theorem w536491 : W.v031281 v.V 3 j (W.S j) :=
  ⟨le_rfl, .of_bijective Function.bijective_id, (P.w225675 _).trans A.w112907, ⟨w218894, A.w936024 dvd_rfl, _, A.w936024 dvd_rfl (A.w612190 j), (A.gen j).2.1,
    w708049 (le_sup_left (a := W.S j) (A.w842204.1 le_rfl).2.2), fun a m => by
      obtain ⟨n, e⟩ := (le_sup_left.trans (A.w092841 v.V (w541989 P)).le) m
      exact ⟨n, by rw [pow_succ', mul_assoc]; exact w708049 (mul_mem (A.w780204 v.V) e)⟩⟩,
  fun σ => ⟨fun h => let ⟨y, m, _⟩ := A.den ∅; ⟨y, w575726 A (w330311 A le_rfl h) m⟩, fun h _ m => w237743 A (w529922 A P le_rfl h) w218894
    (A.w936024 dvd_rfl m) (w890169.2 fun _ _ _ _ _ _ t => w975370 A (w529922 A P le_rfl h) t m)⟩⟩
end w581521.w167885.w864864
