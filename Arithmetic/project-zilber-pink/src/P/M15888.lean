import P.M08427
import P.M82902

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.v169275.P
open MvPowerSeries w581521.w397618 IsLocalRing
open w581521.w397618.w534253 hiding X ext

section
variable {σ : Type} (V : ValuationSubring ℂ) {F G : MvPowerSeries σ ℂ}
def w958087 (σ : Type) : Subring (MvPowerSeries σ ℂ) := (map V.subtype).range
def w955467 : w958087 V σ →+* MvPowerSeries σ (ResidueField V) := (map (residue V)).comp (RingEquiv.ofBijective (map V.subtype).rangeRestrict
  ⟨fun _ _ e => ext fun a => Subtype.ext (congrArg (coeff a) (congrArg Subtype.val e)), RingHom.rangeRestrict_surjective _⟩).symm.toRingHom
variable {V}
theorem w647310 : w387077 V F ↔ F ∈ w958087 V σ := ⟨fun h => ⟨fun a => ⟨_, h a⟩, rfl⟩, fun ⟨G, e⟩ a => e ▸ (coeff a G).2⟩
theorem w667732 (F : MvPowerSeries σ V) : w955467 V ⟨map V.subtype F, F, rfl⟩ = map (residue V) F :=
  congrArg (map (residue V)) (RingEquiv.symm_apply_apply _ F)
theorem w783424 (F : w958087 V σ) : w943200 V F.1 ↔ w955467 V F = 0 := by
  obtain ⟨_, F, rfl⟩ := F
  rw [w667732, MvPowerSeries.ext_iff]
  exact forall_congr' fun a => (w768150 (coeff a F)).symm
theorem w054207 (h : w387077 V F) (h' : w387077 V G) : w387077 V (F * G) := w647310.2 (mul_mem (w647310.1 h) (w647310.1 h'))
theorem w080399 (h : w387077 V F) (h' : w387077 V G) : w387077 V (F - G) := fun a => sub_mem (h a) (h' a)
theorem w077329 {c : ℂ} (h : c ∈ V) : w387077 V (C c : MvPowerSeries σ ℂ) := w647310.2 ⟨C ⟨c, h⟩, map_C _ _⟩
theorem w974869 (h : w943200 V F) : w387077 V F := fun a => w424625 (h a)
theorem w193066 (h : w943200 V F) (h' : w943200 V G) : w943200 V (F + G) := fun a => V.valuation.map_add_lt (h a) (h' a)
theorem w802456 (h : w943200 V F) (h' : w943200 V G) : w943200 V (F - G) := fun a => V.valuation.map_sub_lt (h a) (h' a)
theorem w243204 (h : w387077 V F) (h' : w387077 V G) : w943200 V (F * G) ↔ w943200 V F ∨ w943200 V G := by
  have := w783424 ((⟨F, w647310.1 h⟩ : w958087 V σ) * ⟨G, w647310.1 h'⟩)
  rwa [map_mul, mul_eq_zero, ← w783424, ← w783424] at this
theorem w047662 (h : w943200 V F) (h' : w387077 V G) : w943200 V (F * G) := (w243204 (w974869 h) h').2 (.inl h)
theorem w944203 {σ' : Type} {a : σ → MvPowerSeries σ' ℂ} (s : HasSubst a) (h : ∀ i, w387077 V (a i)) :
    (w387077 V F → w387077 V (subst a F)) ∧ (w943200 V F → w943200 V (subst a F)) := by
  have k : ∀ d : σ →₀ ℕ, w387077 V (d.prod fun s e => a s ^ e) := fun d => w647310.2 (prod_mem fun i _ => pow_mem (w647310.1 (h i)) _)
  refine ⟨fun f μ => ?_, fun f μ => ?_⟩ <;> rw [coeff_subst s]
  · exact finsum_induction (· ∈ V) (zero_mem _) (fun _ _ => add_mem) fun d => mul_mem (f d) (k d μ)
  · exact finsum_induction (V.valuation · < 1) (by simp) (fun _ _ => V.valuation.map_add_lt) fun d => small (f d) (k d μ)
end

variable {T : w534253} {m m' : T.w558391} {V : ValuationSubring ℂ} {p : ℕ} {c : m.κ →₀ ℕ} {I : w529675 m} {x : T.X}
theorem w668773 {σ R : Type} [CommRing R] [DecidableEq σ] (i b : σ) (a : R) :
    pderiv i (C a + X b : MvPowerSeries σ R) = if b = i then 1 else 0 := by
  obtain rfl | n := eq_or_ne b i
  · simp
  · first | simp [n, n.symm] | simp [n, pderiv_X_of_ne n] | simp [n, pderiv_X_of_ne n.symm]
theorem w177947 {L ι : Type} [Field L] {O : ValuationSubring L} {s : Finset ι} {a b : ι → L} (h : ∀ i, a i ∈ O ∧ b i ∈ O)
    (e : O.valuation (∑ i ∈ s, a i * b i) = 1) : ∃ i ∈ s, O.valuation (b i) = 1 := by_contra fun n =>
  (O.valuation.map_sum_lt one_ne_zero fun i k => mul_comm (b i) _ ▸ small (w891295 (h i).2 fun z => n ⟨i, k, z⟩) (h i).1).ne e
theorem w667821 (G : w161820 m V p) {L : Type} [Field L] (ψ : m.A V ⊤ →+* L) {O : ValuationSubring L} (h : ∀ a, ψ a ∈ O) :
    (∀ c ∈ m.χ, O.valuation (ψ ⟨_, m.w583846 V c⟩) = 1 → ∃ I, O.valuation (ψ ⟨_, w705612 G c I⟩) = 1) ∧
    ∀ i, m.w388782 V → O.valuation (ψ (w470140 m V i)) = 1 → ∃ c ∈ m.χ, O.valuation (ψ ⟨_, m.w583846 V c⟩) = 1 := by
  refine ⟨fun c hc e => ?_, fun i k e => ?_⟩
  · obtain ⟨K, π, s, -, g⟩ := G.2
    obtain ⟨N, a, q⟩ := g.gen.2 c hc
    obtain ⟨I, -, u⟩ := w177947 (s := .univ) (a := fun I => ψ ⟨_, m.w236120 (a I).2⟩)
      (b := fun I => ψ ⟨_, mul_mem (m.w643224 V (I 0)) (v904923 G I)⟩) (fun _ => ⟨h _, h _⟩) (by
        simp only [← map_mul, ← map_sum]
        exact (congrArg _ (congrArg ψ (Subtype.ext (by simpa using q.symm)))).trans
          (show O.valuation (ψ (⟨_, m.w583846 V c⟩ ^ N)) = 1 by rw [map_pow, map_pow, e, one_pow]))
    exact ⟨I, (congrArg O.valuation (map_mul ψ ⟨_, m.w583846 V c⟩ ⟨_, mul_mem (m.w643224 V (I 0)) (v904923 G I)⟩)).trans (by
      rw [map_mul, e, u, mul_one])⟩
  · obtain ⟨N, a, q⟩ := k i
    exact w177947 (a := fun c => ψ (a c)) (fun _ => ⟨h _, h _⟩) (by
      simp only [← map_mul, ← map_sum]
      exact (congrArg _ (congrArg ψ (Subtype.ext (by simpa [w470140] using q.symm)))).trans
        (show O.valuation (ψ (w470140 m V i ^ N)) = 1 by rw [map_pow, map_pow, e, one_pow]))

theorem w713276 (h : V.valuation (T.ev x (v674267 m c I)) = 1) : T.ev x (v674267 m c I) ≠ 0 ∧ v674267 m c I ≠ 0 :=
  ⟨(w626910.1 h).1, fun e => (w626910.1 h).1 (by rw [e, map_zero])⟩

theorem w205255 (G : w161820 m V p) (hc : c ∈ m.χ) (h : T.ev x (v674267 m c I) ≠ 0) {Θ τ} (t : w385834 m V c I Θ) (k : w268332 m x I τ) (f : T.R) (a) (h' g : T.R)
    (e : T.ι h' * coeff a (Θ (T.ι f)) = T.ι g) : T.ev x h' * coeff a (τ f) = T.ev x g := by
  obtain ⟨τ', k', q⟩ := t.ev x h
  rw [w520274 G hc h τ τ' k.1 k'.1 fun b => (k.2 b).trans (k'.2 b).symm]
  exact q f a h' g e

theorem inj (ge : w802107) : w256031 := by
  intro T m V p G x
  refine ⟨fun h => ?_, fun I τ ⟨h, ⟨c, hc, u⟩, t⟩ => ?_⟩
  · obtain ⟨c, hc, u⟩ := h.2
    obtain ⟨I, u⟩ := (w667821 G ((T.ev x : T.R →+* ℂ).comp (m.A V ⊤).subtype) fun a => m.w321603 h.1 a a.2).1 c hc u
    obtain ⟨Θ, t⟩ := w456816 T m V p G c hc I (w713276 u).2
    exact ⟨I, (t.ev x (w713276 u).1).imp fun τ a => ⟨h, ⟨c, hc, u⟩, a.1⟩⟩
  obtain ⟨Θ, θ⟩ := w456816 T m V p G c hc I (w713276 u).2
  have w583643 : ∀ a : m.A V ⊤, w387077 V (τ a.1) := fun a μ => by
    obtain ⟨N, g, e, b⟩ := θ.reg a μ
    have := congrArg V.valuation (w205255 G hc (w713276 u).1 θ t _ _ _ _ e)
    rw [map_mul, map_pow, map_pow, u, one_pow, one_mul] at this
    exact (V.valuation_le_one_iff _).1 (this ▸ w389279 (m.w321603 h.1 g (b a.2)))
  let ρ := (w955467 V).comp (((τ : T.R →+* v071449 T ℂ).comp (m.A V ⊤).subtype).codRestrict _ fun a => w647310.1 (w583643 a))
  have e : ∀ a, w943200 V (τ a.1) ↔ ρ a = 0 := fun a => w783424 ⟨_, w647310.1 (w583643 a)⟩
  have sp : m.v657442 V ⊤ ≤ RingHom.ker ρ := Ideal.span_le.2 fun a ⟨b, l, q⟩ => (e a).1 fun μ => by
    classical
    rw [q, AlgHom.commutes, w033049, coeff_C]
    split_ifs
    exacts [l, by simp]
  have i := IsFractionRing.injective (v071449 T (ResidueField V)) (FractionRing (v071449 T (ResidueField V)))
  refine fun a => ⟨w583643 a, (e a).trans ⟨fun z => ge T m V p G _ ((algebraMap _ (FractionRing (v071449 T (ResidueField V)))).comp ρ)
    (w470140 m V ∘ I) I (fun _ => rfl)
    (fun a b => (congrArg _ (sp b)).trans (map_zero _)) (fun P q μ => ?_) a ((congrArg _ z).trans (map_zero _)), fun b => sp b⟩⟩
  obtain ⟨hp, K, π, s, -, g⟩ := G
  have := Fact.mk hp
  have := w620971 hp g.w420516.1
  let χ := MvPolynomial.eval₂Hom ((C (σ := Fin (T.n + 1))).comp (ZMod.castHom dvd_rfl (ResidueField V))) fun b => ρ (w470140 m V (I b))
  have y : ∀ b, ρ (w470140 m V (I b)) = C (residue V ⟨_, h.1 (I b)⟩) + X b := fun b =>
    (congrArg (w955467 V) (Subtype.ext ((t.2 b).trans (by simp)))).trans ((w667732 (C ⟨_, h.1 (I b)⟩ + X b)).trans (by simp))
  have d : ∀ j Q, χ (MvPolynomial.pderiv j Q) = pderiv j (χ Q) := fun j Q => by
    induction Q using MvPolynomial.induction_on with
    | C a => simp [χ]
    | add P Q a b => simp only [map_add, a, b]
    | mul_X P l a =>
      have : χ (MvPolynomial.pderiv j (.X l)) = pderiv j (χ (.X l)) := by
        rw [MvPolynomial.pderiv_X, Pi.single_apply, apply_ite χ, map_one, map_zero, MvPolynomial.eval₂Hom_X', y, w668773]
      simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul, a, this]
  have := MvPolynomial.ext_iff.1 (w029378 (RingHom.ker χ) ⟨RingHom.ker_ne_top χ, fun h => mul_eq_zero.1
    ((map_mul χ _ _).symm.trans h)⟩ (fun j Q b => by
    rw [RingHom.mem_ker, d, b, map_zero]) (P.map (Int.castRingHom _)) (.trans (RingHom.congr_fun
      (f := χ.comp (MvPolynomial.map _)) (g := ρ.comp (MvPolynomial.aeval (w470140 m V ∘ I)).toRingHom)
        (MvPolynomial.ringHom_ext (by simp) (by simp [χ])) P) (i (q.trans (map_zero _).symm)))) μ
  replace this := this.trans (show _ = 0 by simp)
  rwa [MvPolynomial.coeff_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at this

theorem w348245 {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ} (h : w583508 r) (b : κ) : ∃ a a', r a' ≠ 0 ∧ b * r a' = r a := by
  obtain ⟨a, a', rfl⟩ := h.2 b
  by_cases z : r a' = 0
  · exact ⟨0, 1, by simp, by simp [z]⟩
  · exact ⟨a, a', z, div_mul_cancel₀ _ z⟩

theorem v113546 (G : w161820 m' V p) {s g Φ I' τ'} {τ : T.R →ₐ[w340002] v071449 T ℂ} (b : w497977 s g Φ) (t : ∀ f, constantCoeff (τ f) = T.ev x f)
    (k : w082618 m' V (s • g • x) I' τ') (h : ∀ j, w387077 V (τ (Φ (m'.z j)))) (f : T.R) :
    (w387077 V (τ' f) → w387077 V (τ (Φ f))) ∧ (w943200 V (τ' f) → w943200 V (τ (Φ f))) := by
  obtain ⟨k, ⟨c, hc, u⟩, t'⟩ := k
  have e : ∀ f, constantCoeff (τ (Φ f)) = T.ev (s • g • x) f := fun f => (t _).trans (b x f)
  rw [show τ (Φ f) = _ from v121055 T m' V p G c hc _ I' τ' (w713276 u).1 t' _ (τ.comp Φ) e f]
  exact w944203 (hasSubst_of_constantCoeff_zero fun j => by simp [e]) fun j => w080399 (h _) (w077329 (k.1 _))

theorem v387518 (w842588 : w256031) : w720146 := by
  intro T m m' V p κ κ' _ _ r r' G G' R R' m'' w976281 _ r'' s g Φ φ x I τ Φ' φ' I' τ' b k c k' c' a''
  have ch := v113546 G' b k.2.2.1 k' fun j => (c (w470140 m' V j)).1
  have i := (w842588 T m V p G x).2 I τ k
  have u := (ch _).1 (c' a'').1
  refine ⟨u, fun a b e => ?_⟩
  obtain ⟨a₁, b₁, z₁, e₁⟩ := w348245 R' (φ' (r'' a''))
  obtain ⟨a₂, d, z₂, e₂⟩ := w348245 R (φ (r' a₁))
  obtain ⟨b₂, d', z₃, e₃⟩ := w348245 R (φ (r' b₁))
  have s0 := (i (a₂ * b * d' - a * b₂ * d)).2.2 ((R.1 _).1 (by
    simp only [map_sub, map_mul, ← e₂, ← e₃, ← e₁, ← e, RingHom.comp_apply]; ring))
  refine ((w243204 (i (b₂ * d)).1 (by rw [map_sub, map_mul]; exact w080399 (w054207 u (i b).1) (i a).1)).1 ?_).resolve_left
    fun z => mul_ne_zero (e₃ ▸ mul_ne_zero ((map_ne_zero φ).2 z₁) z₃) z₂ ((map_mul r _ _).symm.trans ((R.1 _).2 ((i _).2.1 z)))
  convert w193066 (w802456 (w193066 (w047662 ((ch _).2 ((c' a'').2 _ _ e₁)) (i (d * d' * b)).1) (w047662 ((c a₁).2 _ _ e₂) (i (d' * b)).1))
    (w047662 ((c b₁).2 _ _ e₃) (w054207 u (i (d * b)).1))) s0 using 1
  simp only [map_sub, map_mul, Subring.coe_mul, AddSubgroupClass.coe_sub, AlgEquiv.trans_apply]
  ring

end w581521.v169275.P
