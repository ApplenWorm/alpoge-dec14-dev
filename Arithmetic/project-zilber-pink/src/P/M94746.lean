import P.M64320
import P.M67857
import P.M01167

set_option autoImplicit false
noncomputable section
namespace w399838.w891328.w374256
open w581521 MvPolynomial w909238 U.v129527

theorem v325187 {σ τ R : Type} [CommSemiring R] {f : σ → τ} (i : f.Injective) {P : MvPolynomial σ R} (p : R → Prop) (o : p 0)
    (h : ∀ m, p (P.coeff m)) (m) : p ((rename f P).coeff m) := by
  by_cases e : (rename f P).coeff m = 0
  · rwa [e]
  · obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero f P m e
    rw [coeff_rename_mapDomain f i]
    exact h u
theorem w266092 {B μ : Type} (σ : ℂ ≃+* ℂ) {Z : B → μ → ℂ} {y y' : B} {s : ℂ} (o : s ≠ 0) (e : σ ∘ Z y = s • Z y') :
    (σ ∘ ·) '' w915899 {y} Z = w915899 {y'} Z := by
  have k : ∀ t, σ ∘ (t • Z y) = (σ t * s) • Z y' := fun t => funext fun i =>
    (map_mul σ t _).trans ((congrArg _ (congrFun e i)).trans (mul_assoc _ _ _).symm)
  refine Set.ext fun x => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨z, rfl : z = y, t, t0, rfl⟩, rfl⟩
    exact ⟨_, rfl, _, mul_ne_zero ((map_ne_zero σ).2 t0) o, k t⟩
  · rintro ⟨z, rfl : z = y', t, t0, rfl⟩
    exact ⟨_, ⟨_, rfl, σ.symm (t / s), (map_ne_zero σ.symm).2 (div_ne_zero t0 o), rfl⟩,
      (k _).trans (by rw [σ.apply_symm_apply, div_mul_cancel₀ _ o])⟩
theorem v751435 {ι : Type} (σ : ℂ ≃+* ℂ) {ζ : ℂ} (h : σ ζ = ζ) (x : ι → ℂ) (P : MvPolynomial (Option ι) ℤ) :
    aeval (fun o : Option ι => o.elim ζ (σ ∘ x)) P = σ (aeval (fun o : Option ι => o.elim ζ x) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q a b => rw [map_add, map_add, map_add, a, b]
  | mul_X p i a =>
    rw [map_mul, map_mul, map_mul, a, aeval_X, aeval_X]
    cases i
    exacts [congrArg _ h.symm, rfl]
theorem fin : w383877 := fun w144888 pa lv n L J M s m sl M0 w654583 l Γ w899098 => by
  obtain ⟨r, r', Θ, θ, g, ζ, Z, gi, w894435, w097175, cn⟩ := pa n L J M s m sl M0 w654583 l Γ w899098
  have k := w001584 s
  obtain ⟨w283160, el⟩ := lv n L J M (w927159 s) m ⟨sl.1.trans k, fun a b c => (sl.2 a b c).trans (Int.ofNat_le.2 k)⟩ M0 w654583 (l.trans k) r θ ζ w097175
  have im : ∀ y ∈ v202846 L J, ∀ p : (Fin r → ℂ) → Prop, (∀ x ∈ v439092 L J θ {y}, p x) ↔ ∀ x ∈ v439092 L J Θ {y}, p (x ∘ g) := fun y u p => by
    rw [(cn y u).1, (cn y u).2]
    exact ⟨fun h _ ⟨z, a, t, b, e⟩ => h _ ⟨z, a, t, b, congrArg (· ∘ g) e⟩, fun h _ ⟨z, a, t, b, e⟩ => by
      rw [e]; exact h (t • Z z) ⟨z, a, t, b, rfl⟩⟩
  refine ⟨r', Θ, ζ, w894435, fun V c => ⟨w144888 n L J r' Θ _ _ ζ Γ V w894435 inf_le_left c, fun δ d e K e0 f z w292559 => ?_⟩,
    fun Γ' a S => ⟨fun ω c => ?_, (el Γ' a S).2⟩⟩
  · have w321856 : v748001 L J θ (Γ ⊓ w499190 L J M) Θ K (w927159 s) := ⟨w894435.form.imp fun _ u => ⟨u.2.1, u.2.2.1⟩, w894435.sep, fun σ fx y u => by
      obtain ⟨𝓔, 𝓧, -, eq⟩ := w894435.eqn
      have w := fun P x => v751435 (ι := Fin r') σ (fx ζ z) x P
      obtain ⟨y₀, a, b⟩ := (cn y u).1.ge ⟨y, rfl, 1, one_ne_zero, (one_smul _ _).symm⟩
      have h0 := eq.le ⟨y₀, Set.singleton_subset_iff.2 u a, b⟩
      obtain ⟨y', u', b'⟩ : σ ∘ Z y ∈ v439092 L J Θ (v202846 L J) := eq.ge ⟨fun P p => (w P _).trans (by rw [h0.1 P p, map_zero]),
        h0.2.imp fun P p => ⟨p.1, (w P _).trans_ne ((map_ne_zero σ).2 p.2)⟩⟩
      obtain ⟨x, hx, t, t0, e⟩ : σ ∘ Z y ∈ w915899 {y'} Z := (cn y' u').1.le ⟨y', rfl, b'⟩
      rw [show x = y' from hx] at e
      refine ⟨_, u', ?_⟩
      rw [(cn _ u).1, (cn _ u).2, (cn _ u').1, (cn _ u').2]
      exact ⟨w266092 σ (Z := fun x => Z x ∘ g) t0 (congrArg (· ∘ g) e), w266092 σ t0 e⟩⟩
    obtain ⟨a1, a2, a3⟩ := w283160 Γ ⟨w899098.1, w899098.2.imp fun _ t => ⟨t.1.trans k, t.2⟩⟩ V c r' Θ δ d e K e0 f z w321856 w292559
    refine ⟨a1, a2, fun W o => ⟨?_, (a3 W o).2⟩⟩
    obtain ⟨Y, ⟨𝒢, g1, g2⟩, c⟩ := (a3 W o).1
    refine ⟨Y, ⟨rename g '' 𝒢, Set.forall_mem_image.2 fun P p => ⟨(Nat.cast_le.2 (totalDegree_rename_le g P)).trans (g1 P p).1,
      v325187 gi (· ∈ (K : Set ℂ)) K.zero_mem (g1 P p).2⟩, g2.trans (Set.ext fun y => and_congr_right fun u => ?_)⟩, c⟩
    rw [Set.forall_mem_image]
    exact forall₂_congr fun P _ => (im y u (eval · P = 0)).trans (by simp only [eval_rename])
  obtain ⟨η, p, 𝓔, x, y⟩ := (el Γ' a S).1 ω c
  refine ⟨η, p, rename (Option.map g) '' 𝓔, Set.forall_mem_image.2 fun P h => ⟨(totalDegree_rename_le _ P).trans (x P h).1,
    v325187 (Option.map_injective gi) (fun z : ℤ => |z| ≤ _) (abs_zero.trans_le (Int.natCast_nonneg _)) (x P h).2⟩,
    y.trans (Set.ext fun v => and_congr_right fun u => ?_)⟩
  rw [Set.forall_mem_image]
  refine forall₂_congr fun P _ => (im v u fun x => aeval (fun o : Option (Fin r) => o.elim η x) P = 0).trans (forall₂_congr fun x _ => ?_)
  rw [aeval_rename]
  exact Eq.congr_left (congrArg (aeval · P) (funext fun o => by cases o <;> rfl))

end w399838.w891328.w374256
