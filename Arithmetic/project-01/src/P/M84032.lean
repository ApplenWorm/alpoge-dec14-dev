module
public import P.M50905
public import P.M90723

@[expose] public section

noncomputable section
namespace w439130.w611278.w960669
open v160468 Matrix

namespace w295731

variable {k E Θ : Type} [Field k] [Fintype E] [DecidableEq E] [Fintype Θ] {𝒮 : w192698 k} {𝒜 : v420879 𝒮}
  {Λ : w673210 𝒮.Base E Θ 𝒮.dim}

private theorem w209755 {ι R : Type} [Fintype ι] [CommRing R] (X Y Z : ι → R) (a b : R) :
    ∑ i, X i * (a * Y i + b * Z i) = a * ∑ i, X i * Y i + b * ∑ i, X i * Z i := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem w597875 {ι R : Type} [Fintype ι] [CommRing R] (X Y Z : ι → R) (a b : R) :
    ∑ i, (a * X i - b * Y i) * Z i = a * ∑ i, X i * Z i - b * ∑ i, Y i * Z i := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem w296315 (w573381 : w249991) (p : ℕ) [Fact p.Prime] [CharP k p] (η : w750797 𝒜 Λ)
    {P₀ : v493898 𝒮 → 𝒮.Frame → E → 𝒮.Red} {P : v493898 𝒮 → 𝒮.Frame → E → 𝒮.Coord → 𝒮.Red}
    (hD : w116216 η p P₀ P) (b : ℕ) (hb : 𝒮.rank * 𝒮.w044060 + (𝒮.rank + 1) * 𝒮.w341637 = b)
    (t : kˣ) (z : k) (l : v493898 𝒮) (f : 𝒮.Frame) (e : E) :
    (𝒜.w049599 t).w621966 (P₀ l f e) + z • ∑ i, (𝒜.w049599 t).w621966 (P l f e i) * 𝒮.red (𝒮.frame f i) ^ p =
        (t : k) ^ (p * (𝒮.w552726 + 1) + b) • P₀ l f e ∧
      ∀ i, (t : k) ^ p • (𝒜.w049599 t).w621966 (P l f e i) =
        (t : k) ^ (p * (𝒮.w552726 + 1) + b) • P l f e i := by
  have : CharP 𝒜.Gen p := charP_of_injective_algebraMap' k p
  have : CharP 𝒜.gen.Total p := charP_of_injective_ringHom 𝒜.gen.w335355.injective p
  have hunit : ∀ d : ℤ, algebraMap k 𝒜.Gen ((t : k) ^ d) =
      ((Units.map (algebraMap k 𝒜.Gen : k →* 𝒜.Gen) t ^ d : 𝒜.Genˣ) : 𝒜.Gen) := fun d => by
    rw [← map_zpow, Units.coe_map, Units.val_zpow_eq_zpow_val]; rfl
  have hfac : ((t : k) ^ 𝒮.w044060) ^ 𝒮.rank * ((t : k) ^ 𝒮.w341637) ^ (𝒮.rank + 1) =
      (t : k) ^ b := by
    have h : (t ^ 𝒮.w044060) ^ 𝒮.rank * (t ^ 𝒮.w341637) ^ (𝒮.rank + 1) = t ^ b := by
      rw [← _root_.zpow_natCast, ← _root_.zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, ← _root_.zpow_add,
        ← _root_.zpow_natCast t b, ← hb]
      congr 1
      push_cast
      ring
    simpa [Units.val_zpow_eq_zpow_val] using congrArg Units.val h
  have hc := w816889.w915363 p 𝒜.gen f (𝒜.w920673 f)
    (𝒜.gen.coord ((𝒜.w049599 t).w621966 (P₀ l f e) + z • ∑ i, (𝒜.w049599 t).w621966 (P l f e i) * 𝒮.red (𝒮.frame f i) ^ p) -
      𝒜.gen.coord ((t : k) ^ (p * (𝒮.w552726 + 1) + b) • P₀ l f e))
    (fun i => 𝒜.gen.coord ((t : k) ^ p • (𝒜.w049599 t).w621966 (P l f e i)) - 𝒜.gen.coord ((t : k) ^ (p * (𝒮.w552726 + 1) + b) • P l f e i))
    fun δ ϖ hδ hϖ => by
      obtain ⟨δ', w472162, w107972, w694793⟩ := w141531 w726123 w157695 p _ _ _ _ _ _ _ _
        𝒜.gen.w335355 𝒜.w290419 (𝒜.w049599 t).tow556910 (Units.map (algebraMap k 𝒜.Gen : k →* 𝒜.Gen) t)
        (algebraMap k 𝒜.Gen z) δ ϖ (fun d v w573381 => by rw [(𝒜.w049599 t).w825704 d v w573381, hunit]) hϖ
      have h₁ := w573381 p k E 𝒜.Gen 𝒜.Gen 𝒮 𝒜.gen 𝒜.gen (𝒜.w049599 t).tow556910 η.gen.η η.gen.η
        (algebraMap k 𝒜.Gen ((t : k) ^ 𝒮.w044060)) (algebraMap k 𝒜.Gen ((t : k) ^ 𝒮.w341637))
        (algebraMap k 𝒜.Gen (t : k)) (fun l f e => 𝒜.gen.coord (P₀ l f e))
        (fun l f e i => 𝒜.gen.coord (P l f e i)) δ' ϖ hD.1 (𝒜.w049599 t).compatible
        (fun e => by rw [η.w049599 t e]; funext i; rw [Algebra.smul_def]) w472162 w694793 l f e
      have h₂ := w573381 p k E 𝒜.Gen 𝒜.Gen 𝒮 𝒜.gen 𝒜.gen (w194980.w556910.v419109 _) η.gen.η η.gen.η 1 1 1
        (fun l f e => 𝒜.gen.coord (P₀ l f e)) (fun l f e i => 𝒜.gen.coord (P l f e i)) δ ϖ hD.1
        ⟨fun j => by simp [w194980.w556910.v419109], fun l ω => by
          rw [w194980.w556910.w786458]; simp [w194980.w556910.v419109]⟩
        (fun e => by simp [w194980.w556910.v419109]) hδ hϖ.v419109 l f e
      simp only [w194980.w556910.v419109, RingHom.id_apply, one_pow, one_mul] at h₂
      have w616323 := fun i => w107972 _ (𝒜.w028762 f i)
      simp only [(𝒜.w049599 t).w640002, w616323, 𝒜.gen.w698718,
        (𝒜.w049599 t).w375310 _ _ (𝒮.w382180 f)] at h₁
      have hcoe : ((Units.map (algebraMap k 𝒜.Gen : k →* 𝒜.Gen) t : 𝒜.Genˣ) : 𝒜.Gen) = algebraMap k 𝒜.Gen t := rfl
      simp only [hcoe, map_add, map_sub, map_smul, map_sum, map_mul, map_pow, Algebra.smul_def,
        AlgHom.commutes] at h₁ ⊢
      have hf' := congrArg (algebraMap k 𝒜.Gen) hfac
      simp only [map_mul, map_pow] at hf'
      rw [w209755] at h₁
      rw [w597875]
      linear_combination h₁ - algebraMap k 𝒜.Gen (t : k) ^ (p * (𝒮.w552726 + 1) + b) * h₂ + (algebraMap k 𝒜.Gen (t : k) ^ p *
        (algebraMap k 𝒜.Gen (t : k) ^ 𝒮.w552726) ^ p * 𝒜.gen.coord (𝒮.red (𝒮.jacobian f)) ^ p *
        w158790 𝒜.gen p l (η.gen.η e) ϖ) * hf'
  refine ⟨𝒜.w927926 (sub_eq_zero.1 hc.1), fun i => 𝒜.w927926 (sub_eq_zero.1 (hc.2 i))⟩

end w295731

open w295731 in
public theorem w190282 : w295731 := by
  intro w573381 p _ k E Θ _ _ _ _ _ _ 𝒮 𝒜 Λ η _ P₀ P hD b hb l f e
  have w890153 := fun t z => w296315 w573381 p η hD b hb t z l f e
  have hinf : (Set.univ : Set kˣ).Infinite := by
    have : Infinite (({0}ᶜ : Set k)) := Set.infinite_coe_iff.2 (Set.finite_singleton (0 : k)).infinite_compl
    refine Set.infinite_of_injective_forall_mem (f := fun x : ({0}ᶜ : Set k) => Units.mk0 x.1 x.2) ?_ ?_
    · intro x y h; exact Subtype.ext (congrArg Units.val h)
    · intro x; trivial
  have hPi : ∀ (t : kˣ) i, (𝒜.w049599 t).w621966 (P l f e i) = (t : k) ^ (p * 𝒮.w552726 + b) • P l f e i := by
    intro t i
    have h := (w890153 t 0).2 i
    refine smul_right_injective 𝒮.Red (pow_ne_zero p t.ne_zero) ?_
    simp only [h, smul_smul, ← pow_add]
    ring_nf
  have hP₀ : ∀ t : kˣ, (𝒜.w049599 t).w621966 (P₀ l f e) = (t : k) ^ (p * (𝒮.w552726 + 1) + b) • P₀ l f e := by
    intro t; simpa using (w890153 t 0).1
  have hom : ∀ (c : 𝒮.Red) (w : ℕ), (∀ t : kˣ, (𝒜.w049599 t).w621966 c = (t : k) ^ w • c) → c ∈ 𝒮.grade w := by
    intro c w h
    rcases w261848 k 𝒮.Red 𝒮.grade Set.univ c w hinf fun t _ =>
      ⟨(𝒜.w049599 t).w621966, (𝒜.w049599 t).w375310, by rw [h t, _root_.zpow_natCast]⟩ with h0 | ⟨d, hd, hc⟩
    · rw [h0]; exact Submodule.zero_mem _
    · rwa [← Nat.cast_inj.1 hd]
  refine ⟨hom _ _ hP₀, fun i => hom _ _ (hPi · i), ?_⟩
  have h1 := (w890153 1 1).1
  simp only [hP₀ 1, hPi 1, Units.val_one, one_pow, one_smul] at h1
  simpa using h1

end w439130.w611278.w960669
