import P.M15827
import P.M42522

set_option autoImplicit false

noncomputable section
namespace w810138.w557246
open Matrix w810138.w527224
open w810138.w250134 (w455416 w377109 v436134 val w059768 v827334 w357067 w418758)

section
variable {m n : ℕ} {L : Type} [Field L] [CharZero L] {S : Fin m → ℂ} {X Z N : ℕ} {T : Fin (n + 1) → L}
  {ξ : Fin m → L}

def w682062 (E : IntermediateField (v436134 T) L) (ev : w377109 T →+* ℂ) (w : ValuationSubring ℂ) : Subring L where
  carrier := {f | ∃ α ∈ w455416 T, α ∈ E ∧ w.valuation (val ev α) = 1 ∧ α * f ∈ w455416 T}
  mul_mem' := by
    rintro a b ⟨α, h1, h2, h3, h4⟩ ⟨β, w456038, w475049, w303567, w824431⟩
    refine ⟨α * β, mul_mem h1 w456038, mul_mem h2 w475049, ?_, ?_⟩
    · rw [w250134.v939105 _ (w250134.w727165 h1) (w250134.w727165 w456038), map_mul, h3, w303567, one_mul]
    · rw [mul_mul_mul_comm]; exact mul_mem h4 w824431
  add_mem' := by
    rintro a b ⟨α, h1, h2, h3, h4⟩ ⟨β, w456038, w475049, w303567, w824431⟩
    refine ⟨α * β, mul_mem h1 w456038, mul_mem h2 w475049, ?_, ?_⟩
    · rw [w250134.v939105 _ (w250134.w727165 h1) (w250134.w727165 w456038), map_mul, h3, w303567, one_mul]
    · have : α * β * (a + b) = β * (α * a) + α * (β * b) := by ring
      rw [this]; exact add_mem (mul_mem w456038 h4) (mul_mem h1 w824431)
  one_mem' := ⟨1, one_mem _, one_mem _, by simp, by simpa using one_mem (w455416 T)⟩
  zero_mem' := ⟨1, one_mem _, one_mem _, by simp, by simpa using zero_mem (w455416 T)⟩
  neg_mem' := by
    rintro a ⟨α, h1, h2, h3, h4⟩
    exact ⟨α, h1, h2, h3, by rw [mul_neg]; exact neg_mem h4⟩
variable {E : IntermediateField (v436134 T) L} {ev : w377109 T →+* ℂ} {w : ValuationSubring ℂ}

lemma w666944 {k : ℕ} (hk : w.valuation (k : ℂ) = 1) {f : L} (h : k * f ∈ w455416 T) : f ∈ w682062 E ev w :=
  ⟨k, natCast_mem _ k, natCast_mem _ k, by rwa [w250134.v009364], h⟩
lemma w400014 {f : L} (h : f ∈ w455416 T) : f ∈ w682062 E ev w := w666944 (k := 1) (by simp) (by simpa using h)
lemma w710808 {O : ValuationSubring L} (hT : ∀ i, T i ∈ O) (h : w688599 T E ev w O) : w682062 E ev w ≤ O.toSubring := by
  rintro f ⟨α, h1, h2, h3, h4⟩
  have a1 : O.valuation α = 1 := le_antisymm ((O.valuation_le_one_iff _).2 (w250134.w034976.1 h1 O hT))
    (not_lt.1 fun c => (h α h1 h2 c).ne h3)
  have := (O.valuation_le_one_iff _).2 (w250134.w034976.1 h4 O hT)
  rw [map_mul, a1, one_mul] at this
  exact (O.valuation_le_one_iff _).1 this
lemma w297981 (h : v827334 S X Z T ξ ev N) (hw : ∀ i, S i ∈ w) {f a b : L} (hf : f ∈ w682062 E ev w) (ha : a ∈ w377109 T)
    (hb : b ∈ w377109 T) (e : f * b = a) : w.valuation (val ev a) ≤ w.valuation (val ev b) := by
  obtain ⟨α, h1, -, h3, h4⟩ := hf
  have : val ev (α * a) = val ev (α * f * b) := by rw [mul_assoc, e]
  rw [w250134.v939105 _ (w250134.w727165 h1) ha, w250134.v939105 _ (w250134.w727165 h4) hb] at this
  have t := congrArg w.valuation this
  rw [map_mul, map_mul, h3, one_mul] at t
  rw [t]; exact mul_le_of_le_one_left' (w047497 h w hw h4)
lemma w320463 {O : ValuationSubring L} (hT : ∀ i, T i ∈ O) (h : w688599 T E ev w O) {f : L} (hf : f ∈ w682062 E ev w)
    (hE : f ∈ E) (hq : f ∈ w377109 T) (h0 : O.valuation f < 1) : w.valuation (val ev f) < 1 := by
  obtain ⟨α, h1, h2, h3, h4⟩ := hf
  have := h _ h4 (mul_mem h2 hE) (by
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (w250134.w034976.1 h1 O hT))).trans_lt h0)
  rwa [w250134.v939105 _ (w250134.w727165 h1) hq, map_mul, h3, one_mul] at this
lemma w198980 (h : v827334 S X Z T ξ ev N) (hw : ∀ i, S i ∈ w) : IsLocalRing ↥(w682062 E ev w ⊓ E.toSubring) := by
  have k : ∀ (f : ↥(w682062 E ev w ⊓ E.toSubring)) α, α ∈ w455416 T → α ∈ E → α * f ∈ w455416 T →
      w.valuation (val ev (α * f)) = 1 → IsUnit f := fun f α h1 h2 h4 e => by
    have w085608 : (f : L) ≠ 0 := fun c => by simp [c] at e
    exact IsUnit.of_mul_eq_one ⟨(f : L)⁻¹, ⟨α * f, h4, mul_mem h2 f.2.2, e, by rwa [mul_inv_cancel_right₀ w085608]⟩,
      E.inv_mem f.2.2⟩ (Subtype.ext (mul_inv_cancel₀ w085608))
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun f => ?_
  obtain ⟨α, h1, h2, h3, h4⟩ := f.2.1
  rcases (w047497 h w hw h4).eq_or_lt with e | e
  · exact .inl (k f α h1 h2 h4 e)
  · have : α * ((1 - f : ↥(w682062 E ev w ⊓ E.toSubring)) : L) = α - α * f := by push_cast; ring
    refine .inr (k _ α h1 h2 (this ▸ sub_mem h1 h4) ?_)
    rw [this, w250134.v701206 _ (w250134.w727165 h1) (w250134.w727165 h4), Valuation.map_sub_eq_of_lt_left _ (h3 ▸ e), h3]
lemma w164406 (σ : L ≃ₐ[v436134 T] L) (i : Fin (n + 1)) : σ (T i) = T i :=
  σ.commutes ⟨T i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
lemma w560129 {O : ValuationSubring L} (hO : w250134.Over (w059768 T) (MvPolynomial.X 0) O) (i : Fin (n + 1)) : T i ∈ O := by
  simpa using (hO (MvPolynomial.X i)).1
lemma w548573 {O : ValuationSubring L} (hO : w250134.Over (w059768 T) (MvPolynomial.X 0) O) (σ : L ≃ₐ[v436134 T] L)
    (i : Fin (n + 1)) : T i ∈ v132842 O σ := by
  change σ (T i) ∈ O
  rw [w164406]; exact w560129 hO i

variable [IsAlgClosed L] [FiniteDimensional (v436134 T) E] {O : ValuationSubring L}
lemma w029969 (H : w250134.w848034) (h : v827334 S X Z T ξ ev N) (hw : ∀ i, S i ∈ w) (hO : w250134.Over (w059768 T) (MvPolynomial.X 0) O)
    {f : L} (hE : f ∈ E) {k : ℕ} (hf : T 0 ^ k * f ∈ w682062 E ev w)
    (ht : ∀ σ : L ≃ₐ[v436134 T] L, w688599 T E ev w (v132842 O σ) → σ f ∈ O) : f ∈ w682062 E ev w := by
  obtain ⟨α, h1, h2, h3, h4⟩ := hf
  let φ : w455416 T →+* w := (ev.comp (Subring.inclusion fun _ => w250134.w727165)).codRestrict w fun x => by
    have := w047497 h w hw x.2
    rw [w250134.w273828 _ (w250134.w727165 x.2)] at this
    exact (w.valuation_le_one_iff _).1 this
  have hm : ∀ (a : L) (ha : a ∈ w455416 T), (⟨a, ha⟩ : w455416 T) ∈ (IsLocalRing.maximalIdeal w).comap φ ↔
      w.valuation (val ev a) < 1 := fun a ha => by
    rw [w250134.w273828 _ (w250134.w727165 ha)]; exact w.valuation_lt_one_iff (φ ⟨a, ha⟩)
  have alg : Algebra.IsAlgebraic (v436134 T) L := h.basis.isAlgebraic_field
  have : IsAlgClosure (v436134 T) L := ⟨inferInstance, alg⟩
  obtain ⟨β, w456038, w475049, w303567⟩ := H n L T h.basis O E ((IsLocalRing.maximalIdeal w).comap φ) ⟨α * f, mul_mem h2 hE⟩ k
    inferInstance hO (by rw [mul_left_comm]; exact h4) fun ι hι => by
      let σ : L ≃ₐ[v436134 T] L := AlgEquiv.ofBijective (ι.liftNormal L) (Algebra.IsAlgebraic.algHom_bijective _)
      have e : ∀ b : E, σ b = ι b := fun b => ι.liftNormal_commutes L b
      have w456816 : w688599 T E ev w (v132842 O σ) := fun a ha w712124 c =>
        (hm a ha).1 (hι ⟨a, w712124⟩ ha (e ⟨a, w712124⟩ ▸ (w559312 O _ a).1 c))
      rw [← e]
      change σ (α * f) ∈ O
      rw [map_mul]
      exact mul_mem (w250134.w034976.1 h1 _ (w548573 hO σ) : α ∈ v132842 O σ) (ht σ w456816)
  refine ⟨β * α, mul_mem w456038 h1, mul_mem β.2 h2, ?_, by rw [mul_assoc]; exact w303567⟩
  rw [w250134.v939105 _ (w250134.w727165 w456038) (w250134.w727165 h1), map_mul, h3, mul_one]
  exact le_antisymm (w047497 h w hw w456038) (not_lt.1 fun c => w475049 ((hm _ w456038).2 c))
lemma w132496 (H : w250134.w848034) (h : v827334 S X Z T ξ ev N) (hw : ∀ i, S i ∈ w) (hO : w250134.Over (w059768 T) (MvPolynomial.X 0) O)
    {z q : L} (hz : z ∈ w682062 E ev w) (hq : q ∈ w682062 E ev w) (e : T 0 = z * q) {f : L} (hE : f ∈ E) {k : ℕ}
    (hf : z ^ k * f ∈ w682062 E ev w)
    (ht : ∀ σ : L ≃ₐ[v436134 T] L, O.valuation (σ z) < 1 → w688599 T E ev w (v132842 O σ) → σ f ∈ O) : f ∈ w682062 E ev w := by
  refine w029969 H h hw hO hE (k := k) ?_ fun σ w456816 => ?_
  · rw [e, mul_pow, mul_right_comm]; exact mul_mem hf (pow_mem hq k)
  · have le := w710808 (w548573 hO σ) w456816
    rcases ((O.valuation_le_one_iff (σ z)).2 (le hz)).eq_or_lt with c | c
    · have := (O.valuation_le_one_iff (σ (z ^ k * f))).2 (le hf)
      rwa [map_mul, map_pow, map_mul, map_pow, c, one_pow, one_mul, O.valuation_le_one_iff] at this
    · exact ht σ c w456816
end

theorem w485380 (H : w250134.w848034) : w642110 := by
  intro m n L _ _ _ S X Z T ξ ev N i₀ Q E _ O w ψ M h e w111714 w430347 w907122 hO hN hw ht
  have x : ∀ i, ξ i ∈ w682062 E ev w := fun i => w666944 hN (h.hs i).1
  have q := w250134.w713358 _ x Q
  have z0 : ξ i₀ ≠ 0 := left_ne_zero_of_mul (e ▸ h.basis.1.ne_zero 0)
  have w973183 := pow_ne_zero M z0
  have := w132496 H h hw hO (x i₀) q e (div_mem w430347 (pow_mem w111714 M)) (k := M)
    (by rw [mul_div_cancel₀ _ w973183]; exact w400014 w907122) fun σ c w456816 => by
      rw [← O.valuation_le_one_iff, map_div₀, map_pow, map_div₀, map_pow,
        div_le_one₀ (pow_pos (by simpa [zero_lt_iff] using z0) M)]
      refine (ht σ c w456816).trans (pow_le_pow_left₀ zero_le' ?_ M)
      rw [← w164406 σ 0, e, map_mul, map_mul]
      exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (w710808 (w548573 hO σ) w456816 q))
  have r := w297981 h hw this (w250134.w727165 w907122) (pow_mem (w828737 h i₀) M) (div_mul_cancel₀ _ w973183)
  rwa [w250134.v855644 _ (w828737 h i₀), h.w362701, map_pow] at r

theorem w948686 (w905690 : w805687) (deg : w969794) (H : w250134.w848034) (sys : w777587) : w818717 := by
  intro g M m n hM L _ _ _ I c₀ t τ τ' S X Z T ξ ev N l G v v' w O D hl ho ok gt z0 hN hw mm hO hz w456816 ex
  have M0 : 0 < M := hM.2.1.choose_spec.1.1
  have h := D.mod
  obtain ⟨_, hs⟩ := w905690 g M m n hM.1 M0
  obtain ⟨hζ, hU, -⟩ := hs L I c₀ S X Z T ξ ev N l G h D.two ho ok
  obtain ⟨_, hd⟩ := deg g M m n hM
  have fd := (hd L I c₀ S X Z T ξ ev N l G h D.two hl.pos ok).1
  obtain ⟨v2, w753680⟩ := w613763 w.valuation (by simpa using w628849 w.valuation 2) (w628849 w.valuation N) hN
  have w806244 : w.valuation ((2 ^ g * N : ℕ) : ℂ) = 1 := by push_cast; rw [map_mul, map_pow, v2, w753680]; simp
  have w586492 : 2 ^ g * N ≠ 0 := by have := h.pos; positivity
  have x : ∀ i, ξ i ∈ w682062 (G.K T ξ) ev w := fun i => w666944 w753680 (h.hs i).1
  have u1 : ∀ a, G.U a ∈ w682062 (G.K T ξ) ev w := fun a => w666944 w806244 (by push_cast; exact (hU a).1)
  have w780697 : ∀ a, G.U' a ∈ w682062 (G.K T ξ) ev w := fun a => w666944 w806244 (by push_cast; exact (hU a).2)
  have w087246 : ∀ a, G.U a ∈ w377109 T := fun a => w239502 w586492 (by push_cast; exact (hU a).1)
  have w105579 : ∀ a, G.U' a ∈ w377109 T := fun a => w239502 w586492 (by push_cast; exact (hU a).2)
  have w274113 : ∀ i, ξ i ∈ G.K T ξ := fun i => IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨i, rfl⟩)))
  have e1 : ∀ a, G.U a ∈ G.K T ξ := fun a => IntermediateField.subset_adjoin _ _ (.inl (.inr ⟨a, rfl⟩))
  have e2 : ∀ a, G.U' a ∈ G.K T ξ := fun a => IntermediateField.subset_adjoin _ _ (.inr ⟨a, rfl⟩)
  have w959722 := w828737 h
  rcases t with ⟨T', c₁⟩ | ⟨Z', a', c₁⟩
  · obtain ⟨γ, pm, k, hk⟩ := ex rfl
    refine ⟨γ, pm, ⟨k, hk⟩, mm γ pm ⟨k, fun y => ?_⟩⟩
    have := w320463 (w560129 hO) w456816 (sub_mem (u1 y) (mul_mem (pow_mem (x _) k) (w780697 _)))
      (sub_mem (e1 y) (mul_mem (pow_mem (w274113 _) k) (e2 _))) (sub_mem (w087246 y) (mul_mem (pow_mem (w959722 _) k) (w105579 _))) (hk y)
    rwa [w250134.v701206 _ (w087246 y) (mul_mem (pow_mem (w959722 _) k) (w105579 _)), w250134.v939105 _ (pow_mem (w959722 _) k) (w105579 _),
      w250134.v855644 _ (w959722 _), h.w362701, (gt.2 _).1, (gt.2 _).2] at this
  · obtain ⟨N', s, hs, w110838, hq⟩ := mm
    refine ⟨N', s, hs, w110838, fun a => ?_⟩
    obtain ⟨-, a0, -, -, -, w512847, hρ, -⟩ := D.ty
    obtain ⟨Q, -, w137746⟩ := D.div
    obtain ⟨hτ, -, n0, -, -, rat⟩ := ok.loc
    obtain ⟨S0, w314287⟩ := w113747 sys hl.ne_zero hτ n0
    have S1 : w911996 (2 * l) G.ζ G.U := w826934 G.j G.j.injective (by
      simpa only [ok.root, fun a => (ok.sys a).1] using S0)
    have w966260 : w070671 (2 * l) G.U := fun a => (w314287 a).imp fun m hm c => hm (by rw [← (ok.sys _).1, c, map_zero])
    have w982633 : ξ I.z ≠ 0 := fun c => z0 (by rw [← h.w362701, c, w250134.v767216])
    have := w198980 (E := G.K T ξ) h hw
    let ι := {φ : G.K T ξ →ₐ[v436134 T] L // ∃ σ : L ≃ₐ[v436134 T] L, v163401 (G.K T ξ) σ = φ ∧ O.valuation (σ (ξ I.z)) < 1 ∧
      w688599 T (G.K T ξ) ev w (v132842 O σ)}
    choose σ s1 s2 w624511 using fun i : ι => i.2
    have : Nonempty ι := ⟨⟨_, 1, rfl, hz, w456816⟩⟩
    obtain ⟨η, D', k, w109557, f, f1, f2, w085608, w160708⟩ := w973498 S1 w966260 (by exact_mod_cast ho)
      (w682062 (G.K T ξ) ev w ⊓ (G.K T ξ).toSubring) two_ne_zero
      ⟨w666944 (k := 2) (by simpa using v2) (by simpa using one_mem (w455416 T)), (G.K T ξ).inv_mem (ofNat_mem _ 2)⟩
      w982633 a0 (fun a => ⟨u1 a, e1 a⟩) (fun V hV c hc => by
        obtain ⟨c', e, he⟩ := w019002 sys (dvd_trans (by norm_num) hM.1) M0 hl.ne_zero c
        have eq : G.U ((l : ℤ) • c) = G.ζ e * ξ (I.u c') := G.j.injective (by
          rw [map_mul, ok.root, (ok.sys _).1, he _ hτ _ n0, ← (rat c').1])
        have nz : c' ∉ Z' := fun m => hc (by rw [eq, w512847 c' m, mul_zero])
        refine ⟨a' c', ?_⟩
        rw [eq, map_mul, w522322 _ S1 (by have := hl.pos; omega), one_mul, ← map_pow, (hρ c' nz).1, map_mul, map_pow,
          w314426 V (hV ⟨x _, w274113 _⟩) (hV ⟨x _, w274113 _⟩) (hρ c' nz).2, mul_one, zpow_natCast])
      (fun i : ι => v132842 O (σ i)) (fun i => le_trans inf_le_left (w710808 (w548573 hO _) (w624511 i)))
      (fun i => (w559312 O _ _).2 (s2 i)) (fun f k hf hi => by
        have w864189 : f ∈ G.K T ξ := by
          have := (G.K T ξ).div_mem hf.2 (pow_mem (w274113 I.z) k)
          rwa [mul_div_cancel_left₀ _ (pow_ne_zero k w982633)] at this
        refine ⟨w132496 H h hw hO (x _) (w250134.w713358 _ x Q) w137746 w864189 hf.1 fun ρ c t => ?_, w864189⟩
        have e : σ ⟨_, ρ, rfl, c, t⟩ f = ρ f := DFunLike.congr_fun (s1 ⟨_, ρ, rfl, c, t⟩) ⟨f, w864189⟩
        rw [← e]; exact hi _) ((4 : ℤ) • a)
    have le := w710808 (w560129 hO) w456816
    refine ⟨η, D', k, ⟨w109557, ?_⟩, hq a η D' k ⟨w109557, ?_⟩⟩
    · rw [← map_pow, ← w160708, map_mul, map_pow, w314426 O (le f1.1) (le f2.1) (mul_inv_cancel₀ w085608), one_mul]
    · have w747348 := w297981 h hw f1.1 (pow_mem (w087246 _) D') (pow_mem (w959722 _) k) w160708
      have w583709 := w297981 h hw f2.1 (pow_mem (w959722 I.z) k) (pow_mem (w087246 ((4 : ℤ) • a + (2 * l : ℤ) • η)) D')
        (by rw [← w160708, inv_mul_cancel_left₀ w085608])
      have := le_antisymm w747348 w583709
      rwa [w250134.v855644 _ (w087246 _), w250134.v855644 _ (w959722 _), h.w362701, (gt.2 _).1, map_pow, map_pow] at this

end w810138.w557246
