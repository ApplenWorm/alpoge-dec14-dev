import P.M66587
import P.M81385
import P.M02029

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w933418.w959494
open Matrix LieAlgebra LieModule LieSubalgebra w581521.LT w581521.LT.A w581521.Lie w581521.L Complex
open Module (finrank finBasis)
open Top (w559729)
variable {n r : ℕ} {L : w148367 n} {J : w295602 n ℝ} {E : w559729} {A : Matrix (Fin r) (Fin r) ℤ} {U : w508236 n} {V : Submodule ℂ (w295602 n ℂ)}
  {s : Set (w295602 n ℂ)} {t x y : w295602 n ℂ} {v : Fin r → ℤ} {σ : w509195}

def w039537 (V : Submodule ℂ (w295602 n ℂ)) : w508236 n := (V.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _)
def w397177 (V : Submodule ℂ (w295602 n ℂ)) : Prop := ∀ σ, ∀ v ∈ V, S σ v ∈ V
theorem w121806 : v015092 U ≤ V ↔ ∀ u ∈ U, LT.A.v083616 u ∈ V := Submodule.span_le.trans Set.image_subset_iff
theorem w783293 {u} : LT.A.v083616 u ∈ v015092 U ↔ u ∈ U := (w021289 (y := w729349 u)).trans w619814
theorem w267521 {U' : w508236 n} (h : ∀ u ∈ U, ∀ w ∈ U', B L (LT.A.v083616 u) (LT.A.v083616 w) ∈ V) (a : x ∈ v015092 U) (b : y ∈ v015092 U') : B L x y ∈ V :=
  w413617.1 (w121806.2 (fun u c => w413617.2 fun _ d => w121806 (V := V.comap (B L (LT.A.v083616 u))).2 (h u c) d) a) y b
theorem w651642 (a2 : w810138.F.w410957) (h : w397177 V) : v015092 (w039537 V) = V := by
  classical
  refine le_antisymm (w121806.2 fun _ m => m) fun v m => ?_
  suffices k : ∀ s : Finset (Fin n), ∀ v ∈ V, (∀ i ∉ s, v i = 0) → v ∈ v015092 (w039537 V) from k Finset.univ v m (by simp)
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro v m z
    have e : ∀ k ∈ s, ∀ w ∈ V, (∀ i ∉ s, w i = 0) → w k = 0 → w ∈ v015092 (w039537 V) := fun k a w b c d =>
      ih _ (Finset.erase_ssubset a) w b fun i t => (eq_or_ne i k).elim (· ▸ d) fun q => c i fun u => t (Finset.mem_erase.2 ⟨q, u⟩)
    obtain rfl | v0 := eq_or_ne v 0
    · exact zero_mem _
    obtain ⟨w, w579066, w247127, w187560, w850106⟩ : ∃ w, w ≠ 0 ∧ w ∈ V ∧ (∀ i ∉ s, w i = 0) ∧ w ∈ v015092 (w039537 V) := by
      by_contra! c
      obtain ⟨k, a : v k ≠ 0⟩ := Function.ne_iff.1 v0
      have u1 := V.smul_mem (v k)⁻¹ m
      have w780697 : ∀ i ∉ s, ((v k)⁻¹ • v) i = 0 := fun i t => by simp [z i t]
      have w991243 : ((v k)⁻¹ • v) k = 1 := inv_mul_cancel₀ a
      generalize (v k)⁻¹ • v = u at u1 w780697 w991243
      have u4 : ∀ σ : w509195, ∀ i ∉ s, (S σ u - u) i = 0 := fun σ i t => show σ (u i) - u i = 0 by simp [w780697 i t]
      choose q hq using fun i => w223935 a2 (c := u i) fun σ => congrFun (sub_eq_zero.1 (by_contra fun d =>
        c (S σ u - u) d (sub_mem (h σ u u1) u1) (u4 σ) (e k (by_contra fun t => a (z k t)) _ (sub_mem (h σ u u1) u1) (u4 σ)
          (show σ (u k) - u k = 0 by simp [w991243])))) i
      obtain rfl : LT.A.v083616 q = u := funext hq
      exact c _ (fun d => by simp [d] at w991243) u1 w780697 (w783293.2 u1)
    obtain ⟨k, a : w k ≠ 0⟩ := Function.ne_iff.1 w579066
    simpa using add_mem (e k (by_contra fun t => a (w187560 k t)) _ (sub_mem m (V.smul_mem (v k / w k) w247127))
      (fun i t => by simp [z i t, w187560 i t]) (by simp [a])) (Submodule.smul_mem _ (v k / w k) w850106)
theorem w537922 : finrank ℂ (v015092 U) = finrank ℚ U := by
  have b := finBasis ℚ U
  have e : v015092 U = Submodule.span ℂ (Set.range fun k => LT.A.v083616 (b k)) := le_antisymm (w121806.2 fun x h =>
    (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun k => b.repr ⟨x, h⟩ k, funext fun i => by
      simpa [LT.A.v083616, -Module.Basis.sum_repr] using congrArg (fun z : U => (z.1 i : ℂ)) (b.sum_repr ⟨x, h⟩)⟩)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun k => w783293.2 (b k).2))
  rw [e, finrank_span_eq_card, Fintype.card_fin]
  exact ((linearIndependent_algebraMap_comp_iff (S := ℂ)).2 (b.linearIndependent.map' U.subtype U.ker_subtype) :)
def w557745 (s : Set (w295602 n ℂ)) : Submodule ℂ (w295602 n ℂ) := Submodule.span ℂ {y | ∃ σ, ∃ x ∈ s, S σ x = y}
theorem w548684 (h : ∀ σ, ∀ x ∈ s, S σ x ∈ V) : w557745 s ≤ V := Submodule.span_le.2 (by rintro _ ⟨σ, x, m, rfl⟩; exact h σ x m)
theorem w694448 (σ : w509195) (h : x ∈ s) : S σ x ∈ w557745 s := Submodule.subset_span ⟨σ, x, h, rfl⟩
theorem w748070 : w397177 (w557745 s) := fun σ _ m => w548684 (V := (w557745 s).comap (S σ)) (fun ρ _ a => w694448 (ρ.trans σ) a) m
theorem w964433 (σ : w509195) (h : x ∈ Submodule.span ℂ s) : S σ x ∈ w557745 s :=
  w748070 σ x (Submodule.span_le.2 (fun _ m => w694448 (.refl ℂ) m) h)
theorem w338257 {M : Type} [AddCommGroup M] [Module ℂ M] (f : w295602 n ℂ →ₗ[ℂ] M) {N : Submodule ℂ M} {ι : Type} {g : ι → w295602 n ℂ}
    (h : ∀ σ i, f (S σ (g i)) ∈ N) (m : y ∈ w557745 (Set.range g)) : f y ∈ N :=
  w548684 (V := N.comap f) (fun σ => Set.forall_mem_range.2 (h σ)) m
theorem w207908 {M : Type} [AddCommGroup M] [Module ℂ M] {τ : ℂ →+* ℂ} (f : w295602 n ℂ →ₛₗ[τ] M) {N : Submodule ℂ M} {ι : Type}
    {g : ι → w295602 n ℂ} (h : ∀ i, f (g i) ∈ N) (m : y ∈ Submodule.span ℂ (Set.range g)) : f y ∈ N :=
  Submodule.span_le (p := N.comap f).2 (Set.range_subset_iff.2 h) m
theorem w448296 (f : w295602 n ℂ →ₗ[ℂ] w295602 n ℂ) (h : ∀ u ∈ U, f (LT.A.v083616 u) ∈ V) (m : y ∈ v015092 U) : f y ∈ V := w121806 (V := V.comap f).2 h m
theorem w601222 {u} : u ∈ w039537 V ↔ LT.A.v083616 u ∈ V := Iff.rfl
theorem w350410 (h : x = 0) : x ∈ V := h ▸ zero_mem V
theorem w260936 : LT.A.v083616 (0 : w295602 n ℚ) = 0 := funext fun _ => Rat.cast_zero
theorem w730165 {U' : Submodule ℂ (w295602 n ℂ)} (h : ∀ t ∈ U', ∀ w ∈ V, B L t w ∈ V) : ∀ u ∈ w039537 U', ∀ w ∈ w039537 V, w581521.ad L ℚ u *ᵥ w ∈ w039537 V :=
  fun u a w b => (congrArg (· ∈ V) (w721392 u w)).mpr (h _ a _ b)
theorem w750149 (σ : w509195) (t x : w295602 n ℂ) : B L t (S σ x) = S σ (B L (S σ.symm t) x) := by rw [w474321, w233855]
theorem v594768 {𝓜 : Set (Fin r → ℤ)} (c : w661643 A) (w419095 : Aᵀ = A) (r2 : 2 ≤ r) (ne : 𝓜.Nonempty)
    (h : ∀ μ ∈ 𝓜, ∀ l, μ - A *ᵥ Pi.single l (μ l) ∈ 𝓜) (a : v375591 A v) : ∃ μ ∈ 𝓜, Even (v ⬝ᵥ μ) := by
  obtain ⟨i, m, o, rfl⟩ := a
  induction o with
  | s m l _ ih =>
    obtain ⟨μ, a, b⟩ := ih
    refine ⟨_, h μ a l, (congrArg Even ?_).mp b⟩
    rw [← sub_sub, sub_dotProduct (_ - m), dotProduct_sub, dotProduct_mulVec, sub_vecMul, single_one_vecMul]
    simp [c.two, row]; ring
  | z =>
    obtain ⟨j, d, e⟩ : ∃ j, i ≠ j ∧ A i j ≠ 0 := by
      by_contra! k
      have := c.con {i} ⟨i, rfl⟩ fun _ a j b => by_contra fun z => b (a ▸ k j (Ne.symm z))
      have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.2 r2
      exact Set.singleton_ne_univ i ‹_›
    have e' : A j i = A i j := congrFun₂ w419095 i j
    obtain ⟨δ, δ0, p⟩ := c.pos
    have p1 := congrFun₂ p.isHermitian i j
    have p2 := p.dotProduct_mulVec_pos (x := Pi.single i 1 + Pi.single j 1) fun z => by simpa [d] using congrFun z i
    simp [mulVec_add, c.two, e', e] at p1 p2
    replace e : A i j = -1 := by
      have := c.neg i j d
      have : -2 < A i j := by rw [p1] at p2; nlinarith [δ0 j]
      omega
    obtain ⟨μ, a⟩ := ne
    by_contra! k
    have w456038 := k _ a
    have w475049 := k _ (h _ a j)
    have w303567 := k _ (h _ (h _ a i) j)
    simp [e, e', c.two, Int.odd_iff] at w456038 w475049 w303567
    omega

variable (P : w290982 L J E A U)
abbrev W := w492572 L P.e P.f
abbrev v579514 (i : Fin r) := B L (P.e i) (P.f i)
def w847231 (v : Fin r → ℤ) (x : w295602 n ℂ) : Prop := x ∈ W P ∧ ∀ i, B L (v579514 P i) x = ((v ᵥ* A) i : ℂ) • x
theorem w795240 (i : Fin r) : w847231 P (Pi.single i 1) (P.e i) := ⟨w706950 i, fun j => by rw [single_one_vecMul]; exact (w881442 P).he i j⟩
include P in
theorem w808713 (h : v ≠ 0) : ∃ i, ((v ᵥ* A) i : ℂ) ≠ 0 := by_contra fun z => Top.U.w771953 P.w133764.1
  (exists_vecMul_eq_zero_iff.1 ⟨v, h, funext fun i => Int.cast_eq_zero (α := ℂ).1 (by_contra fun d => z ⟨i, d⟩)⟩)
variable {P}
theorem w847231.tor (h : w847231 P v x) {a : Fin r → ℂ} (e : ∀ i, B L t (P.e i) = a i • P.e i) (f : ∀ i, ∃ b : ℂ, B L t (P.f i) = b • P.f i) :
    B L t x = (∑ k, v k * a k) • x := by
  obtain ⟨m, rfl⟩ : ∃ m, A.map (Int.cast : ℤ → ℂ) *ᵥ m = a := ⟨(A.map Int.cast)⁻¹ *ᵥ a, by
    rw [mulVec_mulVec, mul_nonsing_inv _ (by rw [← Int.cast_det]; exact (Int.cast_ne_zero.2 (Top.U.w771953 P.w133764.1)).isUnit),
      one_mulVec]⟩
  have k : B L (t - ∑ j, m j • v579514 P j) x = 0 := w413617.1 (w351015 w994386 fun i => by
    obtain ⟨b, f⟩ := f i
    have := w707046 (L := L) t (v579514 P i) (P.e i)
    simp only [w707046 t (P.e i), e, f, map_smul, map_add, LinearMap.add_apply, LinearMap.smul_apply, (w881442 P).v273172, smul_smul,
      ← add_smul] at this
    obtain rfl : b = -(A.map (Int.cast : ℤ → ℂ) *ᵥ m) i := by
      linear_combination -(2 : ℂ)⁻¹ * smul_left_injective ℂ ((w881442 P).e0 i) this
    simp only [Submodule.mem_bot, map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, e, f,
      (w881442 P).he, (w881442 P).v229546, smul_smul, ← Finset.sum_smul, ← sub_smul]
    simp [mulVec, dotProduct, mul_comm]) x h.1
  simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, h.2, smul_smul,
    ← Finset.sum_smul, sub_eq_zero] at k
  rw [k]
  simp only [vecMul, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum, map_apply]
  rw [Finset.sum_comm]
  simp only [mul_comm (m _), mul_assoc]
theorem w847231.w375690 (h : w847231 P v x) (cm : w296332 E) (σ : w509195) : B L (v337716 J) (S σ x) = (I * (v ⬝ᵥ P.μ σ : ℤ)) • S σ x := by
  rw [w750149, h.tor (a := fun i => σ.symm (I * P.μ σ i)) (fun i => by rw [← w225435 σ (P.e i), ← w474321, LT.A.w375690, w768669])
    fun i => ⟨_, by rw [← w225435 σ (P.f i), ← w474321, w641150 P cm, w768669]⟩, w768669]
  simp [dotProduct, Finset.mul_sum, mul_left_comm]
theorem w847231.v480196 (h : w847231 P v x) (a : S σ x ∈ W P) (e : ∀ i, S σ (v579514 P i) = -v579514 P i) : w847231 P (-v) (S σ x) := ⟨a, fun i => by
  have := congrArg (S σ) (h.2 i)
  rw [w474321, e, w768669, map_neg, LinearMap.neg_apply, neg_eq_iff_eq_neg] at this
  rw [this, neg_vecMul, map_intCast, Pi.neg_apply, Int.cast_neg, neg_smul]⟩
theorem w847231.w391106 (h : w847231 P v x) : w847231 P (-v) (S w391106 x) := h.v480196 ((w881442 P).w347130 h.1) (w881442 P).v156606
theorem w459975 (cm : w296332 E) (p : LT.A.v921748 E σ (.refl ℂ)) : (∀ v x, w847231 P v x → w847231 P v (S σ x)) ∨ ∀ v x, w847231 P v x → w847231 P (-v) (S σ x) :=
  have i := fun i => ((w881442 P).w470490 i).w059037 (L := L) ((w881442 P).w187845 i)
  (LT.A.v921748.v224196 cm p.symm).imp (fun k v x h => ⟨(w881442 P).w670427 cm p h.1, fun j => by
    have := congrArg (S σ) (h.2 j)
    rwa [w474321, (i j).congr k, w768669, map_intCast] at this⟩) fun k v x h =>
      h.v480196 ((w881442 P).w670427 cm p h.1) fun j => ((i j).conj (σ := .refl ℂ) k).trans ((w881442 P).v156606 j)
variable (P) in
structure w288919 (p : w427199 n ℂ) : Prop where
  mem : ∀ x, p *ᵥ x ∈ W P
  w067924 : ∀ x y, p *ᵥ B L x y = B L x (p *ᵥ y)
  id : ∀ x ∈ W P, p *ᵥ x = x
  line : ∀ v x y, v ≠ 0 → w847231 P v x → x ≠ 0 → w847231 P v y → ∃ c : ℂ, c • x = y
  span : W P ≤ Submodule.span ℂ (Set.range (v579514 P) ∪ {x | x ≠ 0 ∧ ∃ v, v ≠ 0 ∧ v375591 A v ∧ w847231 P v x})
variable (w513829 : J ∈ w715738 L)
include w513829
theorem w025910 (id : ∀ x, ∀ y ∈ W P, B L x y ∈ W P) : ∃ p, w288919 P p := by
  letI := w797567 L ℂ
  letI := la L ℂ
  have := w881889 L ℂ w513829
  let K : LieIdeal ℂ (w295602 n ℂ) := { W P with lie_mem := fun h => id _ _ h }
  have := Top.U.w415211 K
  have t := w881442 P
  obtain ⟨H, b, w747348, w583709, w462446⟩ := Top.U.w007522 (𝔤 := K) (Top.U.w771953 P.w133764.1) P.w133764.1.two (e := fun i => ⟨P.e i, w706950 i⟩)
    (f := fun i => ⟨P.f i, w582439 i⟩) (fun i z => t.e0 i (congrArg Subtype.val z)) (fun i j => Subtype.ext (P.rel i j).1)
    (fun i j => Subtype.ext ((t.v229546 i j).trans (by rw [← Int.cast_neg, Int.cast_smul_eq_zsmul]; rfl)))
    (fun i j d => Subtype.ext (t.w160708 i j d)) (eq_top_iff.2 fun x _ => by
      obtain ⟨y, a, e⟩ := w418082 (W := (LieSubalgebra.map K.incl (lieSpan ℂ K (Set.range (fun i => ⟨P.e i, w706950 i⟩) ∪
        Set.range fun i => ⟨P.f i, w582439 i⟩))).toSubmodule) (fun _ a _ b => LieSubalgebra.lie_mem _ a b)
        (fun i => ⟨⟨_, subset_lieSpan (.inl ⟨i, rfl⟩), rfl⟩, _, subset_lieSpan (.inr ⟨i, rfl⟩), rfl⟩) x.2
      exact (Subtype.ext e : y = x) ▸ a)
  obtain ⟨p, p1, p2, w042049⟩ := Top.U.w100126 K
  obtain ⟨ι, _, β, w, hw⟩ := w117333 b
  have w956954 : ∀ i, (b.h i).1 = v579514 P i := fun i => by rw [← (b.sl2 i).lie_e_f, w583709, w462446]; rfl
  have hs : ∀ x ∈ H, x.1 ∈ Submodule.span ℂ (Set.range (v579514 P)) := fun x m => Submodule.span_le
    (p := (Submodule.span ℂ (Set.range (v579514 P))).comap K.incl.toLinearMap).2
      (Set.range_subset_iff.2 fun i => Submodule.subset_span ⟨i, (w956954 i).symm⟩) (b.coe_cartan_eq_span.le m)
  have k : ∀ v x (a : w847231 P v x) j, β.repr ⟨x, a.1⟩ j ≠ 0 → w j = v := fun v x a j => hw.wt fun z => Subtype.ext (a.tor
    (fun i => by have := congrArg Subtype.val (b.baseSupp_apply_smul_e i z); rw [w583709] at this; exact this.symm) fun i =>
      (Submodule.mem_span_singleton.1 (Submodule.span_le (p := (ℂ ∙ P.f i).comap ((B L).flip (P.f i))).2
        (Set.range_subset_iff.2 fun j => Submodule.mem_span_singleton.2 ⟨_, (t.v229546 i j).symm⟩) (hs _ z.2))).imp fun _ => Eq.symm)
  refine ⟨LinearMap.toMatrix' p, fun x => ?_, fun x y => ?_, fun x a => ?_, fun v x y v0 a x0 a' => ?_, fun x a =>
    v049065 β (W := (Submodule.span ℂ _).comap K.incl.toLinearMap) (y := ⟨x, a⟩) fun j _ => ?_⟩
  · rw [LinearMap.toMatrix'_mulVec]; exact (p1 x).1
  · simp only [LinearMap.toMatrix'_mulVec]; exact w042049 x y
  · rw [LinearMap.toMatrix'_mulVec]; exact p2 x a
  · obtain ⟨j, d⟩ := Finsupp.ne_iff.1 (β.repr.map_ne_zero_iff.2 fun z : (⟨x, a.1⟩ : K) = 0 => x0 (congrArg Subtype.val z))
    have l : ∀ y (a : w847231 P v y), ∃ c : ℂ, c • (β j).1 = y := fun y a' => (Submodule.mem_span_singleton.1 (v049065 β (y := ⟨y, a'.1⟩)
      fun j' d' => hw.inj j j' ((k v x a j d).trans (k v y a' j' d').symm) ((k v x a j d).trans_ne v0) ▸
        Submodule.mem_span_singleton_self _)).imp fun _ => congrArg Subtype.val
    obtain ⟨⟨c, e⟩, c', rfl⟩ := And.intro (l x a) (l y a')
    exact ⟨c' / c, by rw [← e, smul_smul, div_mul_cancel₀ _ (left_ne_zero_of_smul (e.trans_ne x0))]⟩
  · by_cases z : w j = 0
    · exact Submodule.span_mono Set.subset_union_left (hs _ (hw.tor j z))
    refine Submodule.subset_span (.inr ⟨fun d => β.ne_zero j (Subtype.ext d), w j, z, w747348 ▸ hw.w022064 j z, (β j).2, fun i => ?_⟩)
    have := congrArg Subtype.val (hw.w648953 (b.h' i) j)
    simp only [b.baseSupp_apply_h', w747348] at this
    rw [← w956954]
    exact this.trans (congrArg (· • (β j).1) (by simp [vecMul, dotProduct]))
variable {p : w427199 n ℂ} (R : w288919 P p)
include R
theorem w288919.v407508 (h : ∀ y ∈ W P, B L x y = 0) : p *ᵥ x = 0 := w128633 w513829 (ext_iff_mulVec.2 fun y => by
  rw [← w532108, v365672, ← R.w067924, v365672, mulVec_neg, R.w067924, h _ (R.mem y), neg_neg, zero_mulVec])
variable (F : P.v359527)
include F
theorem w288919.v187697 (q : ¬ LT.A.v921748 E σ (.refl ℂ)) (a : x ∈ W P) : p *ᵥ S σ x = 0 := R.v407508 w513829 fun _ b => (w881442 P).w067924 F q a b
theorem w288919.dim (cm : w296332 E) : ∃ d : ℕ, ∀ (k : ℕ) (g : Fin k → w295602 n ℂ), LinearIndependent ℂ g → (∀ i, g i ∈ W P) →
    (∀ σ, LT.A.v921748 E σ (.refl ℂ) → ∀ i, S σ (g i) ∈ Submodule.span ℂ (Set.range g)) → finrank ℂ (w557745 (Set.range g)) = d * k := by
  obtain ⟨θ, w507880, -, w742904, w321930, T, t1, t2⟩ := w031609 cm
  refine ⟨T.card, fun k g li m h => ?_⟩
  have e : w557745 (Set.range g) = Submodule.span ℂ (Set.range fun q : T × Fin k => S q.1.1 (g q.2)) :=
    le_antisymm (w548684 fun σ => Set.forall_mem_range.2 fun i => by
      obtain ⟨τ, a, b⟩ := t1 σ
      rw [← w233855 τ (S σ _), w589823 τ.symm]
      exact Submodule.span_le (p := (Submodule.span ℂ (Set.range fun q : T × Fin k => S q.1.1 (g q.2))).comap (S τ)).2
        (Set.range_subset_iff.2 fun j => Submodule.subset_span ⟨(⟨τ, a⟩, j), rfl⟩) (h (σ.trans τ.symm)
          (fun u c d => τ.symm_apply_eq.2 (w321930 _ _ b u c d).symm) i))
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun q => w694448 _ ⟨_, rfl⟩))
  refine (congrArg (fun V : Submodule ℂ (w295602 n ℂ) => finrank ℂ V) e).trans ((finrank_span_eq_card
    (Fintype.linearIndependent_iff.2 fun c z ⟨ρ, i⟩ => ?_)).trans (by simp))
  have := congrArg (fun u => p *ᵥ S ρ.1.symm u) z
  simp only [map_sum, w768669, mulVec_sum, mulVec_smul, map_zero, mulVec_zero, Fintype.sum_prod_type] at this
  rw [Finset.sum_eq_single_of_mem ρ (Finset.mem_univ ρ) fun σ _ d => Finset.sum_eq_zero fun j _ => by
    rw [w589823, R.v187697 w513829 F (fun q => d (Subtype.ext (t2 _ σ.2 _ ρ.2 (ρ.1.symm_apply_eq.1 (q θ w507880 w742904))))) (m j), smul_zero]] at this
  simp only [w225435, R.id _ (m _)] at this
  exact (map_eq_zero ρ.1.symm).1 (Fintype.linearIndependent_iff.1 li _ this i)
end w581521.w933418.w959494
