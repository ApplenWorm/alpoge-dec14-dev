import P.M09421
import P.M66880
import P.M06462

namespace w595962

open w807688 NumberField MvPolynomial w242173.K w123946

variable {K : w870640} {B : w589644 K} {ι F : Type} [Field F] {c : w874488 B.X ι} {R : Subring F}

theorem w874488.w375031.v947086 {P : AlgebraicGeometry.Spec (.of F) ⟶ B.X.left} {x y : ι → F}
    (h : c.w375031 P x) : c.w375031 P y ↔ ∃ a : Fˣ, y = a • x :=
  v209447.w588642.smul ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩ h

theorem w874488.w375031.v478784 {e : w340002 →+* ℂ} {P : w300491 B (e.comp (algebraMap K w340002))} {x : ι → ℂ} {y : ι → w340002}
    (h : c.w375031 P.v207258 x) (hy : ∀ i, e (y i) = x i) : ∃ Q : w207321 B, c.w375031 Q.v207258 y := by
  obtain rfl := funext hy
  exact (v209447.w588642.v478784 ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩ (algebraMap K w340002) e (P := P.hom) h).imp
    fun _ => And.left

theorem w956529 [NumberField K] {w : w793557 K} (E : v200799 w) (z : K) : z ∈ w461946 w ↔ ‖E.e z‖ ≤ 1 := by
  have : w = w217432.w711555.v113605 (E.e.comp (algebraMap K w340002)) := IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext E.above)
  exact (congrArg (z ∈ w461946 ·) this).to_iff.trans (w217432.w711555.w480797 _)

private theorem w976330 {p : ℕ} [Fact p.Prime] {ε : w340002 →+* PadicAlgCl p} {O : Subring K}
    (mem : ∀ z : K, z ∈ O ↔ ‖ε (algebraMap K w340002 z)‖ ≤ 1) {π : O} (hπ : Irreducible π) {y : ι → w340002}
    (int : ∀ i, y i ∈ v942309 ε) {Φ Ψ : MvPolynomial ι O} {l : ℕ}
    (zero : aeval y (map O.subtype (Φ ^ l - C π * Ψ)) = 0) :
    ‖ε (eval₂ ((algebraMap K w340002).comp O.subtype) y Φ)‖ < 1 := by
  have small : ‖ε (algebraMap K w340002 π)‖ < 1 := not_le.1 fun h => hπ.not_isUnit (.of_mul_eq_one ⟨(π : K)⁻¹, by
    rw [mem, map_inv₀, map_inv₀, norm_inv]
    exact inv_le_one_of_one_le₀ h⟩ (Subtype.ext (mul_inv_cancel₀ fun z => hπ.ne_zero (Subtype.ext z))))
  rw [aeval_def, eval₂_map, eval₂_sub, eval₂_pow, eval₂_mul, eval₂_C, sub_eq_zero] at zero
  refine lt_of_pow_lt_pow_left₀ l zero_le_one ?_
  rw [one_pow, ← norm_pow, ← map_pow, zero, map_mul, norm_mul]
  refine mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) small (w584839.1 ?_)
  rw [eval₂_eq]
  exact sum_mem fun m _ => mul_mem (w584839.2 ((mem _).1 (Ψ.coeff m).2)) (prod_mem fun i _ => pow_mem (int i) _)

theorem w697978 {x : ι → F} {a : Fˣ} : v129616 R (a • x) 1 ↔ v129616 R x (a⁻¹ : Fˣ) := by
  simp [v129616, Units.smul_def, div_eq_mul_inv, mul_comm]

section
variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : w544855 g k Γ} {ψ : ι → V (Fin g) → ℂ} {S : Type} [CommRing S]

private theorem v262091 {q : ℕ} {F : V (Fin g) → ℂ} (h : w463289 X.Ω X.lattice q F) :
    w884518 (2 * k) X.Ω q F := by
  refine ⟨h.1, fun l => ?_⟩
  let m : w811617 (Fin g) := (fun i => l.1 i, fun i => l.2 i)
  have hm : m ∈ w829584 (Fin g) := ⟨fun i _ => ⟨l.1 i, by simp [m]⟩, fun i _ => ⟨l.2 i, by simp [m]⟩⟩
  have e : ((2 * k : ℕ) : ℝ) • w502884 l = v382633 (2 • k • m) := by
    ext <;> simp [v382633, w502884, m, mul_assoc]
  rw [e]
  exact h.2 _ (X.lattice.nsmul_mem (X.exponent m hm) 2)

private theorem w368786 {q : ℕ} (h : ∀ l, w463289 X.Ω X.lattice q (ψ l))
    {Q : MvPolynomial ι ℂ} {n : ℕ}
    (hQ : Q.IsHomogeneous n) : w463289 X.Ω X.lattice (n * q) fun a => eval (ψ · a) Q := by
  refine ⟨(w884518.eval (w := fun _ => q) (x := fun a l => ψ l a) (fun l => v262091 (h l)) fun d hd => ?_).w499379,
    fun l hl => funext fun a => ?_⟩
  · rw [← hQ hd]
    simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul]
  · have e : (ψ · a) = ex ((q : ℝ) * sym (v382633 l) a) • (ψ · (a + v382633 l)) :=
      funext fun b => (congrFun ((h b).2 l hl) a).symm
    rw [e, w310208 hQ, v159054, ← zpow_natCast, ← w368857]
    push_cast
    rw [mul_assoc]

private theorem w264692 {q n : ℕ} (h : ∀ i, w463289 X.Ω X.lattice q (ψ i)) (f : S →+* ℂ)
    {Φ : MvPolynomial ι S} (hΦ : Φ.IsHomogeneous n) : w463289 X.Ω X.lattice (n * q) (fun a => eval₂ f (ψ · a) Φ) ∧
      ∀ z : ℂ, w463289 X.Ω X.lattice (n * q) (z • fun a => eval₂ f (ψ · a) Φ) := by
  have form := w368786 h (hΦ.map f)
  simp only [eval_map] at form
  exact ⟨form, fun z => (w168773 X.Ω X.lattice (n * q)).smul_mem z form⟩

theorem w243033 {σ : Γ} (h : ∀ i, w276763 σ.1 (X.action σ) (ψ i) (ψ i)) {f : S →+* ℂ}
    (hf : ∀ s, σ.1 (f s) = f s) (Φ : MvPolynomial ι S) :
    w276763 σ.1 (X.action σ) (fun a => eval₂ f (ψ · a) Φ) fun a => eval₂ f (ψ · a) Φ := by
  induction Φ using MvPolynomial.induction_on with
  | C s => exact fun a => ⟨1, one_ne_zero, fun _ _ => by simp [hf]⟩
  | add p q hp hq =>
    intro a
    obtain ⟨⟨n, n₀, hn⟩, m, m₀, hm⟩ := And.intro (hp a) (hq a)
    exact ⟨n * m, mul_ne_zero n₀ m₀, fun a' k => by
      simp only [eval₂_add, map_add, hn a' (k.mono (mul_ne_zero n₀ m₀) (dvd_mul_right _ _)),
        hm a' (k.mono (mul_ne_zero n₀ m₀) (dvd_mul_left _ _))]⟩
  | mul_X p i hp => simpa only [eval₂_mul, eval₂_X, Pi.mul_def] using X.w529660 hp (h i)

end

theorem w977094 {r : ℕ} (hr : r.Prime) (scheme : w534156) (regular : w520252)
    (iso : w076655) (w256778 : w422840 r) (retract : w163548 r) (basis : w705380)
    (bounded : w850717 r) (model : w254040) : w916453 (· ≠ r) := by
  intro K _ A w E ne good
  have : Algebra.IsAlgebraic ℚ w340002 := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨e⟩ : Nonempty (w340002 →+* ℂ) := ⟨(IsAlgClosed.lift : w340002 →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨k, X, cont, w420516, model⟩ := model K A e
  replace w420516 := w420516 w E r hr ne.symm good
  have nd : ¬ E.p ∣ r := fun d => ne ((Nat.prime_dvd_prime_iff_eq Fact.out hr).1 d)
  obtain ⟨W, N, Q', Q, q, n, κ, w237499, bal⟩ := retract K e _ k X E.p E.e nd w420516 cont
  obtain ⟨w568087, -, -, low⟩ := bounded K e _ k X E.p E.e nd w420516 cont
  obtain ⟨π, hπ⟩ : ∃ π : (w461946 w).toSubring, Irreducible π :=
    IsDiscreteValuationRing.exists_irreducible (w461946 w)
  have s₀ : 16 * r ^ 2 * q ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ hr.ne_zero)) w237499.ne_zero
  have even : Even (16 * r ^ 2 * q) := ⟨8 * r ^ 2 * q, by ring⟩
  obtain ⟨⟨m, ψ, b, rat⟩, step⟩ := basis K e _ k X w E r _ π hr.two_le s₀ even hπ w420516 cont
    ⟨w568087, fun z => (low 0).2.2.elim fun _ h => h.1 (by simp [z]), fun a => by
      have b₀ : w529675 (Fin (dim A)) r := (low 0).2.2.choose
      simpa using (low (a - w837989 b₀)).2.1 b₀⟩
  obtain ⟨B, c, u, i, w069986, co⟩ := model _ m ψ s₀ ⟨r ^ 2 * q, mul_assoc ..⟩ b.form (fun F h => by
    obtain ⟨x, rfl, -⟩ := b.w223354 F h
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) rat
  refine iso K A B w i (scheme K B w _ c π hπ (regular K B w E e _ c π fun R _ hR => ?_))
  have key := w256778 _ _ k _ X W N Q' Q q n κ _ R m ψ w237499 bal (Subring.map_le_iff_le_comap.2 hR.ge) b
  refine ⟨fun P P' x y hx hy w507285 gy => ?_, fun Φ Ψ d l hΦ hΨ rel P x hx w507285 => ?_⟩
  · obtain ⟨⟨a, rfl⟩, a', rfl⟩ := And.intro (w069986 P) (w069986 P')
    obtain ⟨⟨μ, rfl⟩, ν, rfl⟩ := And.intro ((co a).v947086.1 hx) ((co a').v947086.1 hy)
    obtain ⟨ξ, h⟩ := (key a _ (w697978.1 w507285)).1 a' _ (w697978.1 gy)
    exact ⟨(Units.mk0 ξ h.1)⁻¹ • (ψ · (a - a')), map_sub u a a' ▸ (co _).v947086.2 ⟨_, rfl⟩, w697978.2 h⟩
  obtain ⟨a, rfl⟩ := w069986 P
  obtain ⟨μ, rfl⟩ := (co a).v947086.1 hx
  let f := (e.comp (algebraMap K w340002)).comp (w461946 w).toSubring.subtype
  have form := w264692 b.form f hΦ
  have low : X.w737083 r ((v942309 E.e).toSubring.map e) ((f π)⁻¹ • fun a => eval₂ f (ψ · a) Φ) := by
    intro j t ht
    choose y int hy using fun i => b.integral i j t ht
    obtain ⟨P, p⟩ := (co (v382633 t)).v478784 hy
    rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
    have fix : ∀ (σ : w807688.v050344 (e '' K)) s, σ.1 (f s) = f s := fun σ s => σ.2 _ (Set.mem_image_of_mem e s.1.2)
    have val : eval₂ f (ψ · (v382633 t)) Φ = e (eval₂ ((algebraMap K w340002).comp (w461946 w).toSubring.subtype) y Φ) := by
      rw [eval₂_comp_left, show e ∘ y = (ψ · (v382633 t)) from funext hy, ← RingHom.comp_assoc]
    have lt := w976330 (O := (w461946 w).toSubring) (w956529 E) hπ int (rel P y p)
    exact step _ (fun a => eval₂ f (ψ · a) Φ) ((even.pow_of_ne_zero two_ne_zero).mul_left d) form.1
      (fun σ => w243033 (rat σ) (fix σ) Φ) j t ht _ val lt
  have := (key a _ (w697978.1 w507285)).2 d _ (form.2 _) low
  rw [Pi.smul_apply, smul_eq_mul, Units.val_inv_eq_inv_val, inv_pow, div_inv_eq_mul, mul_assoc,
    ← div_eq_inv_mul, mul_comm] at this
  rwa [Units.smul_def, w670572 _ hΦ]

end w595962
