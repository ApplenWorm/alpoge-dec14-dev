module

public import P.M35400
public import P.M21928
public import P.M18542
import P.M69934

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w711531
open w904492 v747052 w322504
variable {K : Type} [Field K] {ι μ κ : Type} [Fintype ι] [Fintype μ] [Fintype κ]

theorem w225551 {W : Type} [AddCommGroup W] [Module K W] (T : Submodule K (μ → W))
    (hT : ∀ f : Module.End K W, ∀ x ∈ T, (fun i => f (x i)) ∈ T) :
    ∃ (r : ℕ) (t : Matrix μ (Fin r) K) (s : Matrix (Fin r) μ K), s * t = 1 ∧ T = Submodule.map (v089970 W t) ⊤ := by
  classical
  let B : Submodule K (μ → K) :=
    { carrier := {b | ∀ w : W, (fun i => b i • w) ∈ T}
      add_mem' := fun ha hb w => by simp only [Pi.add_apply, add_smul]; exact T.add_mem (ha w) (hb w)
      zero_mem' := fun w => by simp only [Pi.zero_apply, zero_smul]; exact T.zero_mem
      smul_mem' := fun c _ hb w => by simp only [Pi.smul_apply, smul_assoc]; exact T.smul_mem c (hb w) }
  obtain ⟨g, hg⟩ := B.subtype.exists_leftInverse_of_injective B.ker_subtype
  let e := (Module.finBasis K B).equivFun
  let t := LinearMap.toMatrix' (B.subtype ∘ₗ e.symm.toLinearMap)
  let s := LinearMap.toMatrix' (e.toLinearMap ∘ₗ g)
  have left : ∀ b : B, g b = b := fun b => LinearMap.congr_fun hg b
  have fix : ∀ b ∈ B, (t * s).mulVec b = b := fun b hb => by
    simp [t, s, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, left ⟨b, hb⟩]
  refine ⟨_, t, s, ?_, le_antisymm (fun x hx => ?_) ?_⟩
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    exact congrArg _ (LinearMap.ext fun c => by simp [left])
  · refine ⟨v089970 W s x, trivial, funext fun i => ?_⟩
    rw [w240270, ← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
    intro φ
    have := congrFun (fix (fun i => φ (x i)) fun w => hT (φ.smulRight w) x hx) i
    simpa [w830422, sub_eq_zero, Matrix.mulVec, dotProduct] using this
  · rintro _ ⟨y, -, rfl⟩
    rw [show v089970 W t y = ∑ ρ, fun i => t i ρ • y ρ from funext fun i => by simp [w830422, Finset.sum_apply]]
    exact T.sum_mem fun ρ _ => (e.symm (Pi.single ρ 1)).2 (y ρ)

theorem w851346 {M : v747052.{0} K} {S : M.Sub ι} {T : M.Sub μ} {x : ι × μ → M.W} :
    x ∈ (S.w668941 T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr Sub.v089462 (Sub.v205885.trans ?_)
  rw [w216599 Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
  exact Sub.v089462

variable {M : w322504.{0} K} {ρ : Type} [Fintype ρ]

open Classical in
def w943324 (ι : Type) (t : Matrix (μ × κ) ρ K) : Matrix ((ι × μ) × κ) (ι × ρ) K :=
  fun p q => if q.1 = p.1.1 then t (p.1.2, p.2) q.2 else 0

omit [Fintype μ] [Fintype κ] in
theorem w946627 (t : Matrix (μ × κ) ρ K) (z : ι × ρ → M.W) (i : ι) :
    (fun q : μ × κ => v089970 M.W (w943324 ι t) z ((i, q.1), q.2)) = v089970 M.W t fun j => z (i, j) := by
  classical
  funext q
  simp [w830422, w943324, Fintype.sum_prod_type, Finset.sum_ite_irrel]

omit [Fintype ι] in
theorem w893910 {A : M.Sub ι} (c : ρ → K) {z : ι → ρ → M.W} (hz : ∀ j, (fun i => z i j) ∈ A.1) :
    (fun i => ∑ j, c j • z i j) ∈ A.1 := by
  rw [show (fun i => ∑ j, c j • z i j) = ∑ j, c j • fun i => z i j from funext fun i => by simp [Finset.sum_apply]]
  exact A.1.sum_mem fun j _ => A.1.smul_mem _ (hz j)

variable [DecidableEq ρ] {t : Matrix (μ × κ) ρ K} {s : Matrix ρ (μ × κ) K}

theorem w393742 (h : s * t = 1) (A : M.Sub ι) {T : (M.tov747052.v440608 κ).Sub μ} (hT : flat T = Sub.map t ⊤) :
    flat ((w476076 κ A).w668941 T) = (Sub.v361912 fun _ : ρ => A).map (w943324 ι t) := by
  have row : ∀ y : μ → κ → M.W, y ∈ T.1 ↔ ∃ z, v089970 M.W t z = fun q => y q.1 q.2 := fun y => by
    rw [← flat.symm_apply_apply T, w542783, hT]
    exact ⟨fun ⟨z, _, e⟩ => ⟨z, e⟩, fun ⟨z, e⟩ => ⟨z, trivial, e⟩⟩
  refine Sub.ext fun x => w799330.trans (w851346.trans ⟨fun ⟨col, w581994⟩ => ?_, ?_⟩)
  · refine ⟨fun q => v089970 M.W s (fun m => x ((q.1, m.1), m.2)) q.2, Sub.v089462.2 fun j => ?_, funext fun q => ?_⟩
    · exact w893910 (s j) fun m => w290976.1 (col m.1) m.2
    · obtain ⟨z, hz⟩ := (row _).1 (w581994 q.1.1)
      refine (congrFun (w946627 t _ q.1.1) (q.1.2, q.2)).trans ?_
      change v089970 M.W t (v089970 M.W s fun m => x ((q.1.1, m.1), m.2)) _ = _
      rw [← hz, w240270 s, h, v834731, hz]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨fun m => w290976.2 fun k => ?_, fun i => (row _).2 ⟨_, (w946627 t z i).symm⟩⟩
    rw [show (fun i => v089970 M.W (w943324 ι t) z ((i, m), k)) = fun i => ∑ j, t (m, k) j • z (i, j) from
      funext fun i => congrFun (w946627 t z i) (m, k)]
    exact w893910 _ (Sub.v089462.1 hz)

theorem w660432 (ρ : Type) [Fintype ρ] (A : M.Sub ι) :
    w553964 (M := M) (Sub.v361912 fun _ : ρ => A) = Fintype.card ρ * w553964 A := by
  simp [w476142]

theorem w395118 (t : Matrix μ ι K) (h : ∀ x, v089970 M.W t x = 0 → x = 0) (A : M.Sub ι) :
    w553964 (M := M) (A.map t) = w553964 A := by
  have ker : A ⊓ Sub.v663963 t ⊥ = ⊥ := bot_unique fun x hx => h x hx.2
  rw [w361357 t A, ker, w629957, add_zero]

theorem w550316 (h : s * t = 1) (A : M.Sub ι) {T : (M.tov747052.v440608 κ).Sub μ} (hT : flat T = Sub.map t ⊤) :
    w553964 (M := M) (flat ((w476076 κ A).w668941 T)) = Fintype.card ρ * w553964 A := by
  rw [w393742 h A hT, w395118, w660432]
  refine fun z hz => funext fun q => ?_
  have e : v089970 M.W t (fun j => z (q.1, j)) = 0 := by rw [← w946627, hz]; rfl
  have := congrArg (v089970 M.W s) e
  rw [w240270, h, v834731, map_zero] at this
  exact congrFun this q.2

theorem w852187 (h : s * t = 1) : w553964 (M := M) (Sub.map t ⊤) = Fintype.card ρ * M.v296260 := by
  rw [w395118, w038050]
  intro x hx
  rw [← v834731 (R := K) x, ← h, w963817, hx, map_zero]

def w284285 (M : w322504.{0} K) : w322504.{0} K := (M.v440608 (Fin 2)).v746314 (1 / 2) (by norm_num)

theorem w909077 (A : (M.tov747052.v440608 (Fin 2)).Sub ι) : w553964 (M := w284285 M) A = w553964 (M := M) (flat A) / 2 := by
  refine (w744236 (M.v440608 (Fin 2)) _ _ A).trans ?_
  rw [w093861]
  push_cast
  ring

def w987627 (M : w322504.{0} K) : M.tov747052.Hom (w284285 M).tov747052 := w034649 M.tov747052 (Fin 2)

theorem w056045 (A : M.Sub ι) : w553964 (M := w284285 M) ((w987627 M).app ι A) = w553964 A := by
  refine (w909077 (w476076 (Fin 2) A)).trans ?_
  rw [w575722, w660432]
  simp

theorem w584002 (hM : M.v296260 = 1) {𝒰 : Set ((w284285 M).Sub Unit)}
    (h : ∀ f : Module.End K M.W, ∀ U ∈ 𝒰, U.v240138 (f.compLeft (Fin 2))) :
    Indep (Set.range ((w987627 M).app Unit)) 𝒰 := by
  intro ι μ _ _ S T hS hT
  obtain ⟨A, -, rfl⟩ := w718762 (𝒱 := Set.univ) (w987627 M) (fun U hU => hU.imp fun _ e => ⟨trivial, e⟩) hS
  obtain ⟨r, t, s, hst, e⟩ := w225551 (flat (M := M.tov747052) (κ := Fin 2) T).1
    fun f x hx => hT.w050415 (h f) _ hx
  have e' : flat (M := M.tov747052) (κ := Fin 2) T = Sub.map t ⊤ := Subtype.ext e
  rw [w056045, w909077 T, e', w852187 hst, hM]
  refine (w909077 ((w476076 (Fin 2) A).w668941 T)).trans ?_
  rw [w550316 hst A e']
  ring
end w357961.w080701.w711531
