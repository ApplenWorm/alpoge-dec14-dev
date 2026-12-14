import P.M20963
import P.M88317

set_option autoImplicit false
open w399838.w020585 (w856897 w314287 w255117 w654380 w122821 w388578 w443216)
variable {R₀ : ℕ} (B₀ : w399838.w524132 R₀)

section

set_option autoImplicit false
noncomputable section
namespace w581521.w260135.w062698
open Matrix Module w581521.L w581521.LT.A.K w581521.w248003.B Filter
open Algebra (adjoin)
open w692049 (w793557 w277309 w962158)
open E (w870640 v734540 w722121)
open w209888 (w214344 w732326 w490593 w289900 Ext)
open w608183 (w779333 w972854)
open w248003 (w878481 w239167 w108477 w621504 w090718 v512523 w413910 w739779 w813492 w109693)
open w926680 (w871141)
theorem w834700 (w378702 : w621504) {c : ℕ} (h : w399838.w693945.w024799 c) : w399838.w020585.w014947 c := fun k _ A τ r p₀ n w575353 ⟨k', _, o⟩ u u' => by
  have := w086941 k
  obtain ⟨p, v, a, b, b', ⟨g, d, e⟩, f⟩ := h (A.map (w239167 k).subtype) τ r {p₀} ⟨k ⊔ k', inferInstance, fun σ m =>
    ⟨⟨σ, w455086 le_sup_left m⟩, o _ (w455086 le_sup_right m), rfl⟩⟩ (by rintro _ ⟨x, m, rfl⟩; exact ⟨_, n x m, rfl⟩) w575353
    fun q O σ p n v i => ⟨⟨σ, u q O σ p n v i⟩, u' q O _ p n v i, rfl⟩
  exact ⟨p, v, g, d, a, b, Finset.notMem_singleton.1 b', (eq_inv_mul_iff_mul_eq.1 e).symm, by
    simpa [Subgroup.index_map_subtype, (w378702 k).1] using f⟩
end w581521.w260135.w062698
end
end
section

set_option autoImplicit false
noncomputable section
namespace w581521.w260135.w062698
open Matrix Module w581521.L w581521.LT.A.K w581521.w248003.B Filter
open Algebra (adjoin)
open w692049 (w793557 w277309 w962158)
open E (w870640 v734540 w722121)
open w209888 (w214344 w732326 w490593 w289900 Ext)
open w608183 (w779333 w972854)
open w248003 (w878481 w239167 w108477 w621504 w090718 v512523 w413910 w739779 w813492 w109693)
open w926680 (w871141)
variable {S : w911996} (w269440 : w090718) (ne : w289900) (w408590 : v512523)
include w269440 ne w408590
theorem w248670 (w733006 : w399838.w693945.w529003) (D : w063846) (l : ℕ) [Fact l.Prime] {c : ℕ} (h : w399838.w693945.w419452 (Fin D.n) l (2 * D.n ^ 2) 1 c) :
    w399838.w020585.w282134 D l c := by
  have q := w733006 D.n 1
  simp only [w399838.w693945.w236842, one_mul, sub_self, add_zero] at q
  intro C k y R i G p w899098
  obtain ⟨τ, u, v⟩ := w767022 (S := K R (l ^ 2)) (ev R i) (fun _ => w277590 _) ⟨1, one_mem _⟩
  obtain ⟨m, o, -, w⟩ := Subgroup.exists_pow_mem_of_index_ne_zero w899098 τ
  obtain ⟨Q, w087246, w105579, w358612⟩ := q ((R.ϱ l (τ ^ m)).map i)
  obtain ⟨g₁, -, N, e, a2, -, -, w531508, e0, w142267, a7⟩ := h G ((R.ϱ l).comp G.subtype) i (fun _ => Q) ⊤ 1 (fun g => w701691 (p g.2)) inferInstance
    (by simp) fun _ => ⟨w087246, ⟨_, w⟩, w105579⟩
  obtain ⟨j, z⟩ := exists_pow_lt_of_lt_one e0 (Padic.norm_p_lt_one (p := l))
  refine ⟨g₁, g₁.2, N.map G.subtype, Subgroup.map_subtype_le N, j, ?_, ?_,
    fun x b => ⟨⟨x, b.1⟩, w142267 _ trivial fun u v => (w701691 b.2 u v).trans_lt z, rfl⟩, ?_⟩
  · rintro _ ⟨x, b, rfl⟩; exact ⟨_, a2.1 x b g₁, rfl⟩
  · rw [Subgroup.index_map_subtype]
    exact Nat.mul_le_mul_right _ (Subgroup.relIndex_top_right N ▸ w531508)
  · rintro _ ⟨x, b, rfl⟩ τ' t
    exact ((v τ' t).trans (w058720 i w408590 u o).ge).trans (w358612 ((R.ϱ l (g₁ * x)).map i) (one_mul g₁ ▸ a7 x b 0))
end w581521.w260135.w062698
end
end
section

set_option autoImplicit false
noncomputable section
namespace w581521.w248003.B
open Matrix NumberField Module L w608183.w123324
open w692049 (w793557 w277309 w962158 v080436)
open E (w870640 w767836 v734540 w722121)
open w209888 hiding v921748 v893965 w565168
open w608183 (Val w779333 v921748 w972854)
open w926680 (w871141)
variable {S : w911996}
theorem w406009 {D : w063846} {c n : ℕ} (h : w399838.w693945.w020244 S D c n) : w399838.w020585.w132903 S D (c + 4 * (n ^ 2 + 1) + 1) := by
  intro y k η R N X a b w314287 p q
  obtain ⟨r, w575353, r1, h⟩ := h y k η a b
  have := b.1
  have t : ∀ l ∈ N.primeFactors, 0 < l * Nat.card (GL (Fin n) (ZMod l)) ∧ l * Nat.card (GL (Fin n) (ZMod l)) ≤ l ^ (n ^ 2 + 1) :=
    fun l m => by
    have := Fact.mk (Nat.prime_of_mem_primeFactors m)
    exact ⟨mul_pos this.out.pos Nat.card_pos, pow_succ' l _ ▸ Nat.mul_le_mul_left _
      (w606698 n l ▸ Nat.card_le_card_of_injective _ Units.val_injective)⟩
  have o := Finset.prod_pos fun l m => (t l m).1
  refine ⟨_, mul_pos w575353 o, ?_, fun j q O σ u v w i => (R.ex σ).elim fun γ m => (w494461 (pow_pos w314287 j) m).2 (h _ q O σ γ (pow_pos w314287 j) u
    (mt (·.mul_right _) v) (fun l f g => mt (fun d => (d.trans (Finset.dvd_prod_of_mem (a := l) (fun l => l * Nat.card (GL (Fin n) (ZMod l))) (Nat.mem_primeFactors.2
      ⟨f, f.dvd_of_dvd_pow g, w314287.ne'⟩))).mul_left _) v) w (fun a b c => i a c b) (w183225.1 σ.2) m)⟩
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  refine w407332 (le_trans (by simp; positivity) p) (r1.trans (pow_le_pow_left₀ (by positivity) p c))
    ((Real.log_le_self (by positivity)).trans (le_trans ?_ (w541109 q _)))
  exact_mod_cast (Finset.prod_le_prod fun l m => (t l m).2).trans (by
    rw [Finset.prod_pow]; exact Nat.pow_le_pow_left (Nat.le_of_dvd w314287 N.prod_primeFactors_dvd) _)
end w581521.w248003.B
end
end
section

set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
namespace w581521.w260135.v413950
open Matrix Complex w581521.L w581521.w418758 Polynomial Submodule
open Lie (w059037)
open scoped ComplexOrder
variable {D : w063846} {y : w295602 D.n ℝ} {T U V A B : w508236 D.n} {v : w295602 D.n ℚ}
theorem w973664 (a2 : w810138.F.w410957) (D : w063846) : w399838.w020585.w654137 D (D.n.factorial * (1 + D.n ^ 2)) := by
  intro y hy
  obtain ⟨a, w845128, b, w841755, e⟩ := mem_sup.1 (w384980.le (w156905.2 (v040221 hy).ge (w958473 hy).2.2))
  have k := w692346 hy w845128 w841755 e
  generalize D.n.factorial * (1 + D.n ^ 2) = c at k
  obtain ⟨Q, q⟩ := v343061 (span ℂ {z ∈ v015092 (w476996 y) | w873665 c (ad D.L ℂ z)})
  have l : Q ≤ w476996 y := fun x m => w619814.1 (w318149.1 (span_le.2 (fun _ => And.left) ((q x).1 m)))
  have d : _ ≤ v015092 Q := v467982 (fun _ => w581521.w240050.w769822.w223935 a2) (W := span ℂ {z ∈ v015092 (w476996 y) | w873665 c (ad D.L ℂ z)}) (fun τ w m => by
    induction m using span_induction with
    | mem z m =>
      refine subset_span ⟨w125576 τ m.1, ?_⟩
      rw [show ad D.L ℂ (τ ∘ z) = τ.toRingHom.mapMatrix.toIntAlgHom (ad D.L ℂ z) by ext; simp [ad, Matrix.sum_apply], w873665,
        aeval_algHom_apply, m.2, map_zero]
    | zero => rw [show τ ∘ (0 : w295602 D.n ℂ) = 0 from funext fun _ => map_zero τ]; exact zero_mem _
    | add x z _ _ p r => rw [show τ ∘ (x + z) = τ ∘ x + τ ∘ z from funext fun _ => map_add τ _ _]; exact add_mem p r
    | smul s x _ p => rw [show τ ∘ (s • x) = τ s • τ ∘ x from funext fun _ => map_mul τ _ _]; exact smul_mem _ _ p)
    fun x m => by rw [← w572096] at m ⊢; exact v888293 ((q x).2 m)
  have l' : Q ⊔ D.w107538 (D.v804134 y) ≤ D.v804134 y := sup_le (l.trans inf_le_left) (w293545 hy)
  have s : D.v804134 y ≤ Q ⊔ D.w107538 (D.v804134 y) := sInf_le ⟨fun _ a _ b => mem_sup_right (w341699 (l' a) (l' b)),
    w384980.ge (mem_sup.2 ⟨a, w318149.1 ((smul_mem_iff _ I_ne_zero).1 ((smul_mem_iff _ (Nat.cast_ne_zero.2 D.n.factorial_ne_zero)).1
      (d (subset_span ⟨smul_mem _ _ (smul_mem _ _ (w318149.2 w845128)), k⟩)))), b, w841755, e⟩)⟩
  refine w121806 fun z m => (q z).1 ?_
  obtain ⟨u, u1, w, w247127, rfl⟩ := mem_sup.1 (s m.1)
  rwa [w298035 hy w247127 ((Submodule.add_mem_iff_right _ (l u1)).1 m).2, add_zero]
end w581521.w260135.v413950
end
end
section

set_option autoImplicit false
noncomputable section
namespace w581521.w418758
open Matrix Complex w581521.L w581521.w260135 Polynomial
open scoped Kronecker
variable {D : w063846} {y : w295602 D.n ℝ} {U : w508236 D.n}
theorem w723363 (w : w006683) (a2 : w810138.F.w410957) (w924829 : F.w311857) (w485162 : F.w814132) (D : w063846) :
    True ∧ w399838.w020585.w829492 D (4 * ((D.n + 1) ^ D.n * 2)) := ⟨trivial, fun y U 𝔢 h => by
    obtain ⟨m, hm, ρ, i, S, S', J, w617143, w020316, w209388, p⟩ := pre w a2 w924829 w485162 h
    obtain ⟨E, -⟩ := v602423 S S' w617143 w020316 w209388
    obtain ⟨τ, -, u⟩ := p.w316179 E
    obtain ⟨r, c⟩ := w219048 U ((E.Ψ ℚ).toLinearMap ∘ₗ ρ)
    exact ⟨_, by simpa using hm, _, τ, _, r, u, c⟩⟩
end w581521.w418758
end
end
section

set_option autoImplicit false
noncomputable section
namespace w581521.w260135.w036667
open Matrix Complex w581521.L W w418758
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n : ℕ} {L : w148367 n} {ι : Type} [Fintype ι] [DecidableEq ι]
variable (ρ : w295602 n ℚ →ₗ[ℚ] Matrix ι ι ℚ)
variable {D : w063846} {y : w295602 D.n ℝ} {U : w508236 D.n}
theorem w992348 {S : w911996} (pl : w435401) (ge : w802107 S) {D : w063846} {U₀ : w508236 D.n} {c : ℕ} (hc : w399838.w020585.w569078 S D U₀ c) : w399838.w020585.w345723 S D U₀ c := by
  intro y hy k η i ho U 𝔢 g ρ τ d r
  obtain ⟨p, b, T, pp, -, w277002, le, hs, h⟩ := hc y hy k η i ho 0
  refine ⟨p * b, ⟨Nat.mul_pos pp.pos w277002, fun A m cm a sp q O σ qp nd v s => ?_⟩, by exact_mod_cast le⟩
  have := Fact.mk qp
  obtain ⟨P⟩ := (pl q).1
  obtain ⟨e, ⟨e1, -, 𝔱, t1, t2, w823203⟩, e2⟩ := h q P fun z => nd (z ▸ dvd_mul_right _ _)
  obtain ⟨w456038, -, -, w475049⟩ := ge D y k q P i U 𝔢 d
  obtain ⟨C, c1, c2⟩ := (w732350 d.2.1).exists_isCompl
  obtain ⟨ρ', r1, r2⟩ : ∃ ρ' : w295602 D.n ℚ →ₗ[ℚ] w810138.v460876 g ℚ, (∀ x : C, ρ' x = 0) ∧ ∀ x : U, ρ' x = ρ x :=
    ⟨LinearMap.ofIsCompl c2 0 (ρ ∘ₗ U.subtype), by simp, by simp⟩
  replace r1 : ∀ x ∈ 𝔢, ρ' x = 0 := fun x m => r1 ⟨x, c1 (d.2.2.2.1 m)⟩
  replace r2 : ∀ x ∈ U, ρ' x = ρ x := fun x m => r2 ⟨x, m⟩
  have x1 := w496653 (L := D.L) ρ' (V := 𝔢 ⊔ U) ((Submodule.forall_mem_sup _ _).2 fun a p b q => (Submodule.forall_mem_sup _ _).2
    fun a' p' b' q' => by
      rw [w512220, add_mulVec, mulVec_add, mulVec_add, w860166.1 (d.2.2.2.1 p') b q, w605519 a b', w860166.1 (d.2.2.2.1 p) b' q']
      simp only [map_add, neg_zero, map_zero, r1 _ p, r1 _ p', r1 _ (d.1.1.1.2.1 a p a' p'), r2 _ q, r2 _ q',
        r2 _ (d.2.1.1.2.1 b q b' q'), zero_add, (r.2.2.2.1 b q).2 b' q'])
  have sl : w833695 (S.C D) k y P ≤ v015092 (𝔢 ⊔ U) := d.2.2.1 ▸ inf_le_left
  have ul : v015092 U ≤ v015092 (𝔢 ⊔ U) := Submodule.span_mono (Set.image_mono (le_sup_right (a := 𝔢)))
  let R := reindexAlgEquiv ℂ ℂ (finSumFinEquiv (m := g) (n := g))
  have ch : ∀ a : ℂ, a ∈ spectrum ℂ (A.map (algebraMap ℚ ℂ)) ↔ Polynomial.aeval a A.charpoly = 0 := fun a => by
    rw [mem_spectrum_iff_isRoot_charpoly, charpoly_map, Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
  refine w670872 v s P hs (fun z => nd (z.mul_left _)) (t := fun x : Fin D.n × Fin D.n × Fin D.n => e x.1 x.2.1 x.2.2)
    (fun x => e2 _ _ _) A.charpoly_monic.ne_zero (fun φ f1 f2 a ha => v537254 w456038 e1 t1 t2
      (fun s m => w823203 s (Submodule.mem_sup_left m)) (w541791 ρ' ℂ) (fun x p z q => x1 x (sl p) z (sl q)) (w749292 ρ') φ
      (fun x m => ⟨w006465 f1 m, w006465 (fun x => φ.symm_apply_eq.2 (f1 x).symm) m⟩) (fun χ => Matrix.ext fun i j => f2 (χ, i, j))
      (A := (Algebra.ofId ℚ ℂ).mapMatrix A) ?_ (fun x p => ?_) (Matrix.ext fun i j => map_ratCast φ.symm _) ((ch a).2 ha))
    ((ch a).1 sp)
  · refine Algebra.adjoin_le (S := ((Algebra.adjoin ℂ _).restrictScalars ℚ).comap (Algebra.ofId ℚ ℂ).mapMatrix) ?_ m
    rintro _ ⟨x, p, rfl⟩
    have := Algebra.adjoin_le (S := (Algebra.adjoin ℂ (w541791 ρ' ℂ '' w833695 (S.C D) k y P)).comap R.symm.toAlgHom) ?_
      (w475049 _ (R.toLinearMap ∘ₗ w541791 ρ' ℂ) (fun x p => ⟨fun z q => (congrArg R (x1 x (ul p) z (ul q))).trans (by
        rw [map_sub, map_mul, map_mul]; rfl), fun q τ => (map_pow R (w541791 ρ' ℂ (τ ∘ x)) 2).symm.trans (by
          rw [← w749292, ← RingEquiv.mapMatrix_apply, ← map_pow, v728589 r r2 p q, map_zero, map_zero])⟩) _
        (Submodule.subset_span ⟨x, p, rfl⟩))
    · rw [← r2 x p]
      change R.symm (R (w541791 ρ' ℂ (v337716 (w729349 x)))) ∈ Algebra.adjoin ℂ _ at this
      rwa [R.symm_apply_apply, w311613] at this
    rintro _ ⟨_, ⟨-, u⟩, rfl⟩
    obtain ⟨z, q, w, q', rfl⟩ := Submodule.mem_sup.1 u
    refine Algebra.subset_adjoin ⟨z, q, .symm ((R.symm_apply_apply (w541791 ρ' ℂ (z + w))).trans ?_)⟩
    rw [map_add, show w541791 ρ' ℂ w = 0 from w121806 (W := LinearMap.ker _) (fun x m => by
      rw [LinearMap.mem_ker, w311613, r1 x m, map_zero]) q', add_zero]
  · refine w121806 (W := LinearMap.eqLocus (LinearMap.mulLeft ℂ _ ∘ₗ w541791 ρ' ℂ) (LinearMap.mulRight ℂ _ ∘ₗ w541791 ρ' ℂ))
      ((Submodule.forall_mem_sup _ _).2 fun a p b q => show _ * w541791 ρ' ℂ _ = w541791 ρ' ℂ _ * _ from ?_) (sl p)
    rw [w311613, ← map_mul, ← map_mul, map_add, r1 a p, r2 b q, zero_add, cm b q]
end w581521.w260135.w036667
end
end
section

set_option autoImplicit false
noncomputable section
namespace w581521.w260135
open Matrix
theorem w760783 {S : w911996} (w662960 : w435401) {D : w063846} {U₀ : w508236 D.n} {c0 w130284 : ℕ} (hc0 : w399838.w020585.w666061 D c0) (hct : w399838.w020585.w569078 S D U₀ w130284) :
    w399838.w020585.w515434 S D U₀ (2 * w964644 D.L c0 + 4 * w130284) := by
  have hdk := w159967 D.L D.y₀ D.mem
  intro y hy k η w660186 w094721
  obtain ⟨p, b, s, hp, -, hb, hpb, -, hP⟩ := hct y hy k η w660186 w094721 1
  obtain ⟨p', b', s', hp', hpp', hb', w991977, -, hP'⟩ := hct y hy k η w660186 w094721 p
  have hV := (hc0 y w660186.1).2.2.1
  have hl : ∀ (l : ℕ) [Fact l.Prime], ∃ w128421, (w128421 = b ∨ w128421 = b') ∧ ∃ O : ValuationSubring ℂ,
      (∀ q : ℚ, (q : ℂ) ∈ O → padicNorm l q ≤ 1) ∧ ∃ e : Fin D.n → w427199 D.n ℂ, CompleteOrthogonalIdempotents e ∧
        (∀ χ, w853093 O ((w128421 : ℂ) • e χ)) ∧ ∀ s ∈ v015092 (w476996 y), ad D.L ℂ s ∈ Submodule.span ℂ (Set.range e) := by
    intro l _
    obtain ⟨P⟩ := (w662960 l).1
    have hO : ∀ q : ℚ, (q : ℂ) ∈ P.O → padicNorm l q ≤ 1 := by
      intro q hq
      have h1 := (P.int (q : ℚ_[l])).1 (by rwa [map_ratCast])
      rw [Padic.eq_padicNorm] at h1
      exact_mod_cast h1
    by_cases w159769 : l = p
    · obtain ⟨e, ⟨he, w578394, 𝔱, -, -, w217862⟩, -⟩ := hP' l P (fun h => hpp' (h.symm.trans w159769))
      exact ⟨b', Or.inr rfl, P.O, hO, e, he, w578394, fun s hs => w217862 s (Submodule.mem_sup_right hs)⟩
    · obtain ⟨e, ⟨he, w578394, 𝔱, -, -, w217862⟩, -⟩ := hP l P w159769
      exact ⟨b, Or.inl rfl, P.O, hO, e, he, w578394, fun s hs => w217862 s (Submodule.mem_sup_right hs)⟩
  obtain ⟨N, w595136, w729679, w495186⟩ := w714382 D.L hdk (w476996 y) c0 hV b b' hb hb' hl
  refine ⟨N, ⟨w595136, w495186⟩, ?_⟩
  have hη : 0 ≤ η := w094721.1
  have hX2 : (2 : ℝ) ≤ (Module.finrank ℚ k : ℝ) + η + 2 := by
    have := (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)); linarith
  have w817308 : ∀ (q w128421 : ℕ), q.Prime → (q : ℝ) * w128421 ≤ ((Module.finrank ℚ k : ℝ) + η + 2) ^ w130284 →
      (w128421 : ℝ) ≤ ((Module.finrank ℚ k : ℝ) + η + 2) ^ w130284 := by
    intro q w128421 hq h
    refine le_trans ?_ h
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_lt.le
    nlinarith [Nat.cast_nonneg (α := ℝ) w128421]
  have hK : (w964644 D.L c0 : ℝ) ≤ ((Module.finrank ℚ k : ℝ) + η + 2) ^ w964644 D.L c0 := by
    calc (w964644 D.L c0 : ℝ) ≤ 2 ^ w964644 D.L c0 := by exact_mod_cast (Nat.lt_two_pow_self).le
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hX2 _
  calc (N : ℝ) ≤ (w964644 D.L c0 : ℝ) ^ 2 * (b : ℝ) ^ 2 * (b' : ℝ) ^ 2 := by exact_mod_cast w729679
    _ ≤ (((Module.finrank ℚ k : ℝ) + η + 2) ^ w964644 D.L c0) ^ 2 * (((Module.finrank ℚ k : ℝ) + η + 2) ^ w130284) ^ 2 *
        (((Module.finrank ℚ k : ℝ) + η + 2) ^ w130284) ^ 2 := by
        gcongr
        · exact w817308 p b hp (by exact_mod_cast hpb)
        · exact w817308 p' b' hp' (by exact_mod_cast w991977)
    _ = ((Module.finrank ℚ k : ℝ) + η + 2) ^ (2 * w964644 D.L c0 + 4 * w130284) := by ring

end w581521.w260135
end
end
section

set_option autoImplicit false
namespace w581521.w260135
theorem w773689 {S : w911996} {D : w063846} {U₀ : w508236 D.n} {w794073 ce cc w032096 : ℕ} (hcs : w399838.w020585.w666061 D w794073) (hce : w399838.w020585.w453021 S D ce)
    (hcc : w399838.w020585.w515434 S D U₀ cc) (hca : w399838.w020585.w186867 S D U₀ w032096) : w399838.w020585.w483016 S D U₀ (cc + ce + w032096) := by
  intro y hy k η w660186 w094721
  obtain ⟨⟨𝔢, U, w554030⟩, -, -, w813456⟩ := hcs y w660186.1
  obtain ⟨N, hN, w729679⟩ := hcc y hy k η w660186 w094721
  obtain ⟨N', hN', hN'le⟩ := hce y k η 𝔢 w660186 w094721 w554030.1
  obtain ⟨N'', w862039, w341391⟩ := hca y hy k η w660186 w094721 U 𝔢 w554030
  refine ⟨N * N' * N'', (w813456 𝔢 U w554030).2.2 N N' N'' hN hN' w862039, ?_⟩
  have hX : (0 : ℝ) ≤ (Module.finrank ℚ k : ℝ) + η + 2 := by
    have := w094721.1; positivity
  push_cast
  rw [pow_add, pow_add]
  exact mul_le_mul (mul_le_mul w729679 hN'le (by positivity) (pow_nonneg hX _)) w341391 (by positivity)
    (mul_nonneg (pow_nonneg hX _) (pow_nonneg hX _))


end w581521.w260135
end
include B₀
section

set_option autoImplicit false
noncomputable section
namespace w581521.w260135.w062698
open Matrix Module w581521.L w581521.LT.A.K w581521.w248003.B Filter
open Algebra (adjoin)
open w692049 (w793557 w277309 w962158)
open E (w870640 v734540 w722121)
open w209888 (w214344 w732326 w490593 w289900 Ext)
open w608183 (w779333 w972854)
open w248003 (w878481 w239167 w108477 w621504 w090718 v512523 w413910 w739779 w813492 w109693)
open w926680 (w871141)
variable {S : w911996} (w269440 : w090718) (ne : w289900) (w408590 : v512523)
include w269440 ne w408590
variable (w102136 : w722121 → w108477) (w378702 : w621504) (w665164 : w413910) (x : Ext S)
include w102136 w378702 w665164 x
omit w269440 ne w408590 w102136 w378702 w665164 x in
theorem w740368 (I K a b b' c c' n : ℕ) (_ : I ≤ R₀) (_ : K ≤ R₀) (_ : a ≤ R₀) (_ : b ≤ R₀) (_ : b' ≤ R₀) (_ : c ≤ R₀) (_ : c' ≤ R₀)
    (_ : n ≤ R₀) : ∃ e, w399838.w693945.w236842 (fun _ : True => w232604 I K a b b' c c' n) e ∧ e ≤ w399838.A 30 R₀ :=
  ⟨_, fun X _ _ _ _ _ _ _ _ _ _ x _ _ _ _ _ _ _ J d s t t' u p N N' B =>
    have x' := x.trans_eq (pow_one X).symm
    have p := p.trans (w541109 (w407332 x (w407332 x (w407332 x (w380233 x (J.trans (w693794 x I)) d) (w407332 x s (w407332 x t (w407332 x t' (u.trans (w693794 x K))))))
      (one_le_two.trans x')) x') c)
    w380233 x p (B.trans (w541109 (w380233 x x' (w380233 x (N.trans (w541109 p c')) (N'.trans (w541109 p c')))) n)), (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | with_reducible (first | apply w399838.w693945.ad B₀ | apply w399838.w693945.v665522 B₀ | apply w399838.w693945.w857491 B₀ | apply w399838.w693945.w249014 B₀ | apply w399838.w020585.v662648) | exact w399838.w693945.w220534 B₀ (by decide))⟩
end w581521.w260135.w062698
end
end
section

set_option autoImplicit false
noncomputable section
namespace w581521.w260135.w062698
open Matrix Module w581521.L w581521.LT.A.K w581521.w248003.B Filter
open Algebra (adjoin)
open w692049 (w793557 w277309 w962158)
open E (w870640 v734540 w722121)
open w209888 (w214344 w732326 w490593 w289900 Ext)
open w608183 (w779333 w972854)
open w248003 (w878481 w239167 w108477 w621504 w090718 v512523 w413910 w739779 w813492 w109693)
open w926680 (w871141)
variable {S : w911996} (w269440 : w090718) (ne : w289900) (w408590 : v512523)
include w269440 ne w408590
variable (w102136 : w722121 → w108477) (w378702 : w621504) (w665164 : w413910) (x : Ext S)
include w102136 w378702 w665164 x
theorem w506182 (kf : w399838.K.w663842) (w733006 : w399838.w693945.w529003) (a2 : w810138.F.w410957) (log : w209888.w938007) (w929797 : w813492) (w319400 : w739779) (mk : w109693) (w553964 : w938007)
    (w031609 : w435401) (w592866 : w240711) (w509020 : w086137 S) (gen : w802107 S) {D : w063846} {U₀ : w508236 D.n} (i₀ : w399838.w693945.w616840 S D U₀ R₀) (e₀ : w399838.w020585.w671489 S D R₀) :
    w856897 40 R₀ (w399838.w020585.w569078 S D U₀) := by
  have s := i₀.w996693
  have n₀ := i₀.sz.1
  obtain ⟨r₀, r₁, _, r2, w641148, ⟨c, c', c₂, ζ, z₀, c0, az, w265582⟩, -⟩ := i₀.w265582
  obtain ⟨-, ⟨c₀, c₃, m768693⟩, ⟨c₁, c₄, w113447⟩, ⟨cp, w319233, pl⟩, a, a₀, st⟩ := e₀
  obtain ⟨_, id⟩ := w319400 D
  obtain ⟨_, w592866⟩ := w592866 D
  replace st := @w248670 w269440 ne w408590 w733006 D 3 _ _ st
  obtain ⟨b, b₀, w517237⟩ : w856897 6 R₀ (w399838.w020585.w132903 S D) := by
    obtain ⟨c, _, n, _, h⟩ := i₀.w444202
    exact ⟨_, (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | with_reducible (first | apply w399838.w693945.ad B₀ | apply w399838.w693945.v665522 B₀ | apply w399838.w693945.w857491 B₀ | apply w399838.w693945.w249014 B₀ | apply w399838.w020585.v662648) | exact w399838.w693945.w220534 B₀ (by decide)), @w406009 _ _ _ _ h⟩
  replace pl := w834700 w378702 pl
  dsimp only [w399838.w020585.w282134, w399838.w020585.w132903, w399838.w020585.w014947, w399838.w693945.w236842] at st w517237 pl
  obtain ⟨i⟩ := (w031609 3).1
  have w622489 := IntermediateField.mem_adjoin_simple_self ℚ ζ
  have := IntermediateField.adjoin.finiteDimensional az.isIntegral
  obtain ⟨-, -, -, -, -, -, -, f₀⟩ := kf R₀ {ζ} B₀ (by rintro _ rfl; exact z₀)
  generalize IntermediateField.adjoin ℚ {ζ} = F at *
  have := w086941 F
  obtain ⟨f₁, f₂⟩ := f₀
  obtain ⟨r', r₂, r1, u'⟩ : ∃ r ≤ w399838.A 1 R₀, 0 < r ∧ w248003.w581013 r (w239167 F) := ⟨_, by
    rw [Int.abs_eq_natAbs] at f₂; exact_mod_cast f₂, Int.natAbs_pos.2 (NumberField.discr_ne_zero F), (w378702 F).2⟩
  have M0 : 0 < 3 ^ 2 * r₀ := by positivity
  obtain ⟨e, h, e₁⟩ := w740368 (w399838.w693945.w641148 (j := 10) B₀) (a * ((3 ^ 2 * r₀) ^ D.n ^ 2 * finrank ℚ F)) (r' * (c' + 3).factorial) c₀
    (3 ^ 2 * r₀ * b) (3 ^ 2 * r₀ * c₁) cp c' (D.n ^ 2) (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | with_reducible (first | apply w399838.w693945.ad B₀ | apply w399838.w693945.v665522 B₀ | apply w399838.w693945.w857491 B₀ | apply w399838.w693945.w249014 B₀ | apply w399838.w020585.v662648) | exact w399838.w693945.w220534 B₀ (by decide))
    (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | with_reducible (first | apply w399838.w693945.ad B₀ | apply w399838.w693945.v665522 B₀ | apply w399838.w693945.w857491 B₀ | apply w399838.w693945.w249014 B₀ | apply w399838.w020585.v662648) | exact w399838.w693945.w220534 B₀ (by decide))
    (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | with_reducible (first | apply w399838.w693945.ad B₀ | apply w399838.w693945.v665522 B₀ | apply w399838.w693945.w857491 B₀ | apply w399838.w693945.w249014 B₀ | apply w399838.w020585.v662648) | exact w399838.w693945.w220534 B₀ (by decide))
    (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | with_reducible (first | apply w399838.w693945.ad B₀ | apply w399838.w693945.v665522 B₀ | apply w399838.w693945.w857491 B₀ | apply w399838.w693945.w249014 B₀ | apply w399838.w020585.v662648) | exact w399838.w693945.w220534 B₀ (by decide))
    (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | with_reducible (first | apply w399838.w693945.ad B₀ | apply w399838.w693945.v665522 B₀ | apply w399838.w693945.w857491 B₀ | apply w399838.w693945.w249014 B₀ | apply w399838.w020585.v662648) | exact w399838.w693945.w220534 B₀ (by decide))
    (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | with_reducible (first | apply w399838.w693945.ad B₀ | apply w399838.w693945.v665522 B₀ | apply w399838.w693945.w857491 B₀ | apply w399838.w693945.w249014 B₀ | apply w399838.w020585.v662648) | exact w399838.w693945.w220534 B₀ (by decide))
    (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | with_reducible (first | apply w399838.w693945.ad B₀ | apply w399838.w693945.v665522 B₀ | apply w399838.w693945.w857491 B₀ | apply w399838.w693945.w249014 B₀ | apply w399838.w020585.v662648) | exact w399838.w693945.w220534 B₀ (by decide))
    (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | with_reducible (first | apply w399838.w693945.ad B₀ | apply w399838.w693945.v665522 B₀ | apply w399838.w693945.w857491 B₀ | apply w399838.w693945.w249014 B₀ | apply w399838.w020585.v662648) | exact w399838.w693945.w220534 B₀ (by decide))
  refine ⟨e, e₁.trans_eq w399838.w693945.w400815, fun y hy k η hi' hh' p₀ => ?_⟩
  obtain ⟨k₀, _, w219224, hi, hh, w614456⟩ := m768693 y k η hi' hh'
  obtain ⟨R⟩ := mk D _ k₀ y hi
  have := hi'.2.1
  have w512593 := hh'.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := by positivity
  have d1 : (finrank ℚ k₀ : ℝ) ≤ finrank ℚ k := by exact_mod_cast Submodule.finrank_mono (s := k₀.toSubmodule) (t := k.toSubmodule) w219224
  generalize hX : finrank ℚ k + η + 2 = X at w614456 ⊢
  have w838305 : 2 ≤ X := by linarith
  have w862646 : finrank ℚ k₀ + finrank ℚ k * η + 2 ≤ X ^ (3 ^ 2 * r₀) :=
    le_trans (by rw [← hX]; nlinarith [mul_nonneg d0 w512593]) (pow_le_pow_right₀ (by linarith) (by omega : 2 ≤ _))
  obtain ⟨t, t0, t1, t2⟩ := w517237 R _ _ hi hh M0 w862646 ((w693794 w838305 _).trans (le_self_pow₀ (one_le_pow₀ (by linarith)) four_ne_zero))
  obtain ⟨r, w575353, w080042, w113447⟩ := w113447 y k₀ _ hi hh
  have o : v522024 (K R (3 ^ 2 * r₀) ⊓ (w239167 F).subgroupOf (w239167 k₀)) := (w642305 R M0).v467638 ⟨F, inferInstance, fun _ a => a⟩
  obtain ⟨g₁, a1, N, a2', j, a3, w560602, w531508, w142267⟩ := st R i.j _ (inf_le_left.trans (w755441 (dvd_mul_right _ _))) (o.v498322 w378702)
  have w450000 := Int.natAbs_pos.2 (NumberField.discr_ne_zero k₀)
  obtain ⟨p, w, g, w747348, w583709, w462446, w623347, w810668, w355749⟩ := pl k₀ N g₁ ((NumberField.discr k₀).natAbs * (t * (r * (r' * (c' + 3).factorial)))) p₀ a3
    (by positivity) ((o.v467638 (w642305 R (pow_pos three_pos j))).mono w531508) (w435785 (w378702 k₀).2 (dvd_mul_right _ _)) fun q O σ a b c d =>
      have := t2 (j + 1) q O σ a (mt (fun f => (f.mul_right _).mul_left _) b) c d
      w531508 ⟨⟨w755441 (dvd_pow_self _ j.succ_ne_zero) this, u' q O σ a (mt (fun f => (((f.mul_right _).mul_left _).mul_left _).mul_left _) b) c d⟩,
        w755441 (pow_dvd_pow_of_dvd_of_le ((dvd_pow_self 3 two_ne_zero).mul_right r₀) j.le_succ) this⟩
  have w042049 := w090264 w w462446 ((((dvd_mul_left _ _).mul_left _).mul_left _).mul_left _)
  obtain ⟨m1, w066881⟩ := mul_mem a1 (a2' w747348)
  replace w142267 := w142267 g w747348
  generalize g₁ * g = σ at *
  obtain ⟨γ, mk⟩ := R.ex σ
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, w265582, -, ce, -⟩ := w265582 p w y γ w583709 (w641148 y hi.1 hy) ((w494461 (by omega) mk).1 (w755441 (dvd_mul_left _ _) m1))
    (by omega) (w810668 ▸ w183225.1 w066881 _ w622489) (w113447 p w (mt (fun d => ((d.mul_right _).mul_left _).mul_left _) w462446) (w810668 ▸ w183225.1 σ.2)) (w810668 ▸ mk)
  obtain ⟨θ, e1, e2, w694113, ⟨n, n1, j', w570428⟩, n', w074350, w809400, w888237⟩ := ce x.ar.1
  obtain ⟨w085608, -, g1, g2, ⟨_, -, w731638⟩, -⟩ := w265582.frob
  have w001209 : w343542 δ *ᵥ z = z := w934931 (W := (w343542 δ).mulVecLin.eqLocus .id).2 (fun a h => (w506176 δ a).trans (congrArg w729349 (g2 a h))) w265582.tor.1.2.2
  have cm : Commute (ad D.L ℝ z) (w343542 θ) := Algebra.commute_of_mem_adjoin_singleton_of_commute
    (w437417 (Rat.castHom ℝ) e1) ((w608183.w123324.w883293 (Rat.castHom ℝ) g1.1 z).trans (congrArg (ad D.L ℝ · * _) w001209)).symm
  obtain ⟨sep, -⟩ := id z w265582.tor.1.1 θ n n' (p ^ j') w694113.1 cm.eq.symm
    (fun ω h => (Algebra.commute_of_mem_adjoin_singleton_of_commute e1 ((w929797 D).1 𝔱 δ (Submodule.ext fun b =>
      w860166.trans (w265582.tor.2.1 b).symm) ⟨(isUnit_iff_isUnit_det _).2 w731638.2.1.isUnit, g1.1⟩ g2 ω h).symm).eq.symm) w570428 w809400 w888237
  obtain ⟨β, 𝒮, w564077, w704652, w113818, w553221⟩ := small a2 w.hp.1 (w915505 w265582.tor.1.1).2 (by
    rw [mul_neg, neg_mul, ← mul_assoc, mul_assoc _ _ (w343542 θ), ((Commute.one_left _).add_left ((cm.pow_left 2).smul_left 2)).eq, ← mul_assoc]
    exact congrArg (-(· * _)) ((w608183.w123324.w883293 (Rat.castHom ℝ) w694113.1).w825663 (mul_nonsing_inv _
      ((Rat.castHom ℝ).map_det θ ▸ w570428.2.1.isUnit.map _)))) sep w570428 w809400 w888237
  refine ⟨p, β, 𝒮, w.hp.1, w623347, w564077, ?_, w113818, fun l _ P lp => ?_⟩
  · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at w355749
    refine h X _ _ _ _ _ _ _ _ _ _ w838305 (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) ?_ (by linarith) (by rwa [Nat.cast_natAbs, Int.cast_abs]) (pow_mul X _ b ▸ t1) (w080042.trans (w541109 w862646 c₁))
      (Real.log_le_self (by positivity)) w355749 (by exact_mod_cast n1) (by exact_mod_cast w074350) w704652
    exact_mod_cast w560602.trans (Nat.mul_le_mul_left _ (Subgroup.index_inf_le.trans (Nat.mul_le_mul (w957964 R M0).2 (by
      have := (Subgroup.relIndex_top_right _).trans (w378702 F).1
      exact this ▸ Subgroup.relIndex_le_of_le_right le_top (this ▸ finrank_pos.ne')))))
  have t := w665164 D _ k₀ y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk w265582
  obtain ⟨W, -, w247127, -, w850106, -⟩ := t l lp
  obtain ⟨W', -, w392929, -, w231367, -⟩ := t 3 (by omega)
  obtain ⟨T, ε, v1, v2, v3, w490815, w269817, v6⟩ := w553221 l P W lp w247127.1.1 w247127.2.1 w247127.2.2
  obtain ⟨m, o, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (w957964 R (pow_pos (Fact.out : l.Prime).pos 2)).1 (σ ^ (c * f))
  obtain ⟨m', o', A, w087246, w105579, w358612⟩ := w602511 w553964 P log h
  rw [← pow_mul, ← pow_mul] at w105579 w358612
  replace w105579 := w547646 (v6 _ (pow_mem (w437417 (Rat.castHom ℂ) e2) _) _ (w396678 P.j w850106 (m * m'))) w105579
  have w382937 := w597919 w553964 P (w466935 w269440 ne w408590 w102136 w378702 w665164 x s hy R i.j hi hh w142267 l P.j)
  rw [← w058720 i.j w408590 (w755441 (dvd_mul_right _ _) m1) (mul_pos (mul_pos c0 w085608) (mul_pos o o')), w485511 _ w392929 w231367, ← w485511 P.j w247127 w850106] at w382937
  rw [← (w509020 D y k₀ l P hi).2.2 k w219224 inferInstance] at w087246 w382937
  obtain ⟨⟨𝔢, U, de⟩, s1, s2, -⟩ := w592866 y hi.1
  obtain ⟨hu, w582664, -⟩ := w509020 D y k l P hi'
  obtain ⟨w456038, w475049, -⟩ := gen D y k l P hi' U 𝔢 de
  obtain ⟨w123008, w617143, w020316, w209388⟩ := w194421 hu w582664 rfl w456038 w475049 s1 s2 w087246 (v1.v376620 w105579) fun b q => (w382937 b q).trans (w655443 w358612)
  exact ⟨ε, ⟨v2, v3, w123008, w617143, w020316, fun s q => w269817 _ (w547646 w105579 (w209388 s q))⟩, w490815⟩
end w581521.w260135.w062698
end
end
