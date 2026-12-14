module

public import P.M26387
public import P.M18057
public import P.M22993
public import P.M22305
public import P.M92575
public import P.M60767

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w920300.w296662.w565755.v084879
open w357961 w357961.w560388 w920300.w296662
open w357961.w080701 (w702044 w617383 w234091 v663444)
open Matrix

namespace w920868

variable {p : ℕ} [Fact p.Prime]

def w946033 {B : Type} [Fintype B] (ν : B → ℕ) (x : B → v608917 p) : w844553 p :=
  Finsupp.mapDomain ν (Finsupp.equivFunOnFinite.symm x)

def w746031 {B : Type} [Fintype B] (ν : B → ℕ) (C : Set (w844553 p)) (M : Matrix B B (v608917 p)) : Prop :=
  ∀ x : B → v608917 p, w946033 ν x ∈ C → w946033 ν (M *ᵥ x) ∈ C

variable {B : Type} [Fintype B] {ν : B → ℕ}

theorem w047822 (hν : ν.Injective) (x : B → v608917 p) (b : B) : w946033 ν x (ν b) = x b := by
  rw [w946033, Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _) hν.injOn (Set.mem_univ b)]
  simp

theorem w734000 (x : B → v608917 p) {l : ℕ} (hl : l ∉ Set.range ν) : w946033 ν x l = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ hl

theorem w895374 (x : B → v608917 p) {l : ℕ} (hl : ∀ b, ν b ≠ l) : w946033 ν x l = 0 :=
  w734000 x (by rintro ⟨b, rfl⟩; exact hl b rfl)

theorem w374663 (hν : ν.Injective) {w : w844553 p} {x : B → v608917 p} (h : ∀ b, w (ν b) = x b)
    (h' : ∀ l ∉ Set.range ν, w l = 0) : w = w946033 ν x := by
  ext l
  by_cases hl : l ∈ Set.range ν
  · obtain ⟨b, rfl⟩ := hl
    rw [h, w047822 hν]
  · rw [h' l hl, w734000 x hl]

theorem w911845 {m : ℕ} (a : w617383 p m) (l : ℕ) : w018176 a l = ((a l).val : v608917 p) := by
  simp [w018176]

theorem w679868 {m : ℕ} (l : ℕ) (c : ZMod (p ^ (m + 1))) :
    w018176 (Finsupp.single l c) = Finsupp.single l (c.val : v608917 p) := by
  ext k
  rw [w911845]
  by_cases h : l = k <;> simp [h]

theorem w852728 {m : ℕ} (l : ℕ) : w018176 (v663444 l : w617383 p m) = Finsupp.single l 1 := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  rw [w679868, ZMod.val_one, Nat.cast_one]

theorem w055473 {m : ℕ} (j : ℕ) (u : w617383 p m) (w : w844553 p) :
    w988010 (w519805 j u) w = w + w j • w018176 (u.erase j) := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  have key : ∀ l, w018176 ((w519805 j u).1 (v663444 l)) =
      Finsupp.single l 1 + if l = j then w018176 (u.erase j) else 0 := by
    intro l
    rcases eq_or_ne l j with rfl | hl
    · simp only [w586894, ↓reduceIte]
      ext k
      rw [w911845, Finsupp.add_apply, Finsupp.add_apply, w911845]
      rcases eq_or_ne k l with rfl | hk
      · simp [ZMod.val_one]
      · simp [Ne.symm hk]
    · simp only [w371780 u hl, hl, ↓reduceIte, add_zero, w852728]
  unfold w988010
  simp_rw [key, smul_add, smul_ite, smul_zero, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [Finsupp.sum_add, Finsupp.sum_single, Finsupp.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.1 h, zero_smul]

theorem w515440 {m : ℕ} (c : ℤ) :
    (p : v608917 p) ^ (m + 1) ∣ (((c : ZMod (p ^ (m + 1))).val : ℕ) : v608917 p) - (c : v608917 p) := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h : ((p ^ (m + 1) : ℕ) : ℤ) ∣ ((c : ZMod (p ^ (m + 1))).val : ℤ) - c := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, sub_self]
  simpa using (Int.castRingHom (v608917 p)).map_dvd h

omit [Fact p.Prime] in
theorem w105072 {m j f : ℕ} {u : w617383 p m} (hu : u f = 0) : v481252 (w519805 j u) (hyp 1 f) = hyp 1 f :=
  w454582 fun v => by
    rw [w705900, w705900, w892202, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.erase_apply]
    split_ifs <;> simp [hu]

theorem w659912 [DecidableEq B] (a b : B) (c : v608917 p) (x : B → v608917 p) (k : B) :
    (transvection a b c *ᵥ x) k = x k + if k = a then c * x b else 0 := by
  rw [transvection, add_mulVec, one_mulVec, Pi.add_apply, single_mulVec, Function.update_apply, Pi.zero_apply]

variable {m : ℕ} {F : Finset ℕ} {C : Set (w844553 p)}

theorem w224188 (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (hcong : ∀ v v' : w844553 p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) → v.v341837 (m + 1) v' → v' ∈ C)
    {g h : Matrix B B (v608917 p)} (hgh : ∀ a b, (p : v608917 p) ^ (m + 1) ∣ g a b - h a b) (hg : w746031 ν C g) :
    w746031 ν C h := by
  intro x hx
  refine hcong _ _ (hg x hx) (fun f hf => w895374 _ (hF f hf))
    (fun f hf => w895374 _ (hF f hf)) fun l => ?_
  by_cases hl : l ∈ Set.range ν
  · obtain ⟨k, rfl⟩ := hl
    rw [w047822 hν, w047822 hν]
    simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib, ← sub_mul]
    exact Finset.dvd_sum fun c _ => (hgh k c).mul_right _
  · rw [w734000 _ hl, w734000 _ hl, sub_zero]
    exact dvd_zero _

theorem w013251 [DecidableEq B] (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (hcong : ∀ v v' : w844553 p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) → v.v341837 (m + 1) v' → v' ∈ C)
    (w399197 : ∀ (g : w234091 p m) (v : w844553 p), v ∈ C → (∀ f ∈ F, v f = 0) →
      (∀ f ∈ F, g.1 (v663444 f) = v663444 f ∧ v481252 g (hyp 1 f) = hyp 1 f) → w988010 g v ∈ C)
    {a b : B} (hab : a ≠ b) (c : ℤ) : w746031 ν C (transvection a b (c : v608917 p)) := by
  intro x hx
  have w713276 : ν a ≠ ν b := hν.ne hab
  have w307406 : ∀ f ∈ F, w946033 ν x f = 0 := fun f hf => w895374 _ (hF f hf)
  have hm := w399197 (w519805 (ν b) (Finsupp.single (ν a) (c : ZMod (p ^ (m + 1))))) _ hx w307406 fun f hf =>
    ⟨w371780 _ (hF f hf b).symm, w105072 (Finsupp.single_eq_of_ne (hF f hf a).symm)⟩
  rw [w055473, Finsupp.erase_single_ne w713276.symm, w679868, w047822 hν] at hm
  refine hcong _ _ hm (fun f hf => ?_) (fun f hf => w895374 _ (hF f hf)) fun l => ?_
  · simp [w307406 f hf, Finsupp.single_eq_of_ne (hF f hf a).symm]
  · by_cases hl : l ∈ Set.range ν
    · obtain ⟨k, rfl⟩ := hl
      rw [w047822 hν, w659912, Finsupp.add_apply, w047822 hν, Finsupp.smul_apply]
      by_cases hk : k = a
      · subst hk
        rw [Finsupp.single_eq_same]
        simp only [↓reduceIte]
        rw [smul_eq_mul, add_sub_add_left_eq_sub, mul_comm (c : v608917 p),
          ← mul_sub]
        exact (w515440 c).mul_left _
      · simp [Finsupp.single_eq_of_ne (hν.ne hk), hk]
    · have hla : l ≠ ν a := fun h => hl ⟨a, h.symm⟩
      rw [Finsupp.add_apply, w734000 _ hl, w734000 _ hl, Finsupp.smul_apply,
        Finsupp.single_eq_of_ne hla]
      simp

theorem w211991 [DecidableEq B] (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (w269974 : ∀ (a : ℕ) (t : (w702044 p)ˣ) (v : w844553 p), v ∈ C → (∀ f ∈ F, v f = 0) → a ∉ F →
      v.update a (WittVector.teichmuller p (t : w702044 p) * v a) ∈ C) (a : B) (t : (w702044 p)ˣ) :
    w746031 ν C (diagonal (Function.update 1 a (WittVector.teichmuller p (t : w702044 p)))) := by
  intro x hx
  have hs := w269974 (ν a) t _ hx (fun f hf => w895374 _ (hF f hf)) fun h => hF _ h a rfl
  convert hs using 1
  symm
  refine w374663 hν (fun k => ?_) fun l hl => ?_
  · rw [Finsupp.update_apply, mulVec_diagonal, w047822 hν, w047822 hν]
    by_cases hk : k = a
    · subst hk
      simp
    · simp [hν.ne hk, Function.update_of_ne hk]
  · have hla : l ≠ ν a := by rintro rfl; exact hl ⟨a, rfl⟩
    simp [Finsupp.update_apply, hla, w734000 _ hl]

end w920868

open w920868 in
theorem w922798 : w920868 := by
  intro w565702 w807590 p _ m F C hint hcong w399197 w269974 v w573381 w498977
  classical
  obtain ⟨e, he⟩ := Infinite.exists_notMem_finset (F ∪ v.support)
  have heF : e ∉ F := fun h => he (Finset.mem_union_left _ h)
  have w000881 : v e = 0 := Finsupp.notMem_support_iff.1 fun h => he (Finset.mem_union_right _ h)
  let ν : Option v.support → ℕ := fun o => o.elim e Subtype.val
  have hν : ν.Injective := by
    rintro (_ | ⟨a, ha⟩) (_ | ⟨b, hb⟩) h
    · rfl
    · exact (Finsupp.mem_support_iff.1 hb ((show b = e from h.symm) ▸ w000881)).elim
    · exact (Finsupp.mem_support_iff.1 ha ((show a = e from h) ▸ w000881)).elim
    · exact congrArg some (Subtype.ext h)
  have hF : ∀ f ∈ F, ∀ b, ν b ≠ f := by
    rintro f hf (_ | ⟨a, ha⟩) rfl
    · exact heF hf
    · exact Finsupp.mem_support_iff.1 ha (w498977 _ hf)
  let w : Matrix Unit v.support (v608917 p) := fun _ l => v l
  have hw : w012146 w := by
    obtain ⟨w702372, w308160⟩ := w573381
    rw [w012146, linearIndependent_unique_iff]
    intro h
    have h0 := congrFun h ⟨w702372, Finsupp.mem_support_iff.2 w308160.ne_zero⟩
    exact (w308160.map WittVector.constantCoeff).ne_zero (by simpa [WittVector.constantCoeff_apply, w] using h0)
  obtain ⟨i, g, hg, w908846⟩ := w807590 p v.support Unit w hw
  have hQ := (w565702 p (m + 1) (Option v.support) (w746031 ν C)
    (fun a b c hab => w013251 hν hF hcong w399197 hab c) (fun a t => w211991 hν hF w269974 a t)
    (fun x hx => by rwa [one_mulVec]) (fun g h hg hh x hx => by rw [← mulVec_mulVec]; exact hg _ (hh x hx))
    (fun g h hgh hg => w224188 hν hF hcong hgh hg)).2 gᵀ (by rw [det_transpose, hg])
  set r : Option v.support := some (i ())
  have hbasis : w946033 ν (Pi.single r 1) ∈ C := by
    have hmem := hint (v663444 (ν r)) ⟨w598421 p m 0 (ν r), by simp [w080701.v099498, w860378]⟩
      fun f hf => Finsupp.single_eq_of_ne (hF f hf r).symm
    rw [w852728] at hmem
    convert hmem using 1
    symm
    refine w374663 hν (fun k => ?_) fun l hl => ?_
    · by_cases hk : k = r
      · subst hk
        simp
      · rw [Finsupp.single_eq_of_ne (hν.ne hk), Pi.single_eq_of_ne hk]
    · exact Finsupp.single_eq_of_ne fun h => hl ⟨r, h.symm⟩
  convert hQ _ hbasis using 1
  rw [mulVec_single_one]
  refine w374663 hν (fun k => ?_) fun l hl => ?_
  · rcases k with _ | l
    · simp [ν, w000881, r, (w908846 ()).1]
    · simp [ν, r, (w908846 ()).2, w]
  · by_contra h
    exact hl ⟨some ⟨l, Finsupp.mem_support_iff.2 h⟩, rfl⟩

end w920300.w296662.w565755.v084879
