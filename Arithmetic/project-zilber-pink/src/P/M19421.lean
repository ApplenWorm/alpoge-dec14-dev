module

public import P.M98568

@[expose] public section

open Finsupp

noncomputable section

namespace w357961.w080701.w975521

variable {q : ℕ} (ι : ℕ ↪ ℕ)

private theorem w613107 (hq : 2 ≤ q) (l : ℕ) : w855532.size (v558972 q l) = q := by
  simp [v558972, w855532.size]; omega

theorem w957760 {l l' : ℕ} : v558972 q l = v558972 q l' ↔ l = l' := ⟨congrArg Prod.snd, fun h => h ▸ rfl⟩

theorem w851228 (hq : 2 ≤ q) {l : ℕ} {ω ω' : w131897} :
    v724479 q l ω = v724479 q l ω' ↔ ω (v558972 q l) = ω' (v558972 q l) := by
  have h (ω : w131897) : (ω (v558972 q l) : ℕ) < q := (ω (v558972 q l)).isLt.trans_eq (w613107 hq l)
  simp only [v724479, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (h _), Fin.val_inj]

variable (q) in
def ev (ω : w131897) : (ℕ →₀ ZMod q) →ₗ[ZMod q] ZMod q :=
  linearCombination (ZMod q) fun l => v724479 q (ι l) ω

theorem w567384 (ω : w131897) (l : ℕ) : ev q ι ω (single l 1) = v724479 q (ι l) ω := by simp [ev]

theorem w480998 {ω ω' : w131897} {a : ℕ →₀ ZMod q}
    (h : ∀ l ∈ a.support, ω (v558972 q (ι l)) = ω' (v558972 q (ι l))) :
    ev q ι ω a = ev q ι ω' a := Finset.sum_congr rfl fun l hl => by simp only [v724479, h l hl]

open Classical in
def v600458 (ω : w131897) (x : ℕ → ZMod q) : w131897 := fun n =>
  if h : ∃ l, v558972 q (ι l) = n then Fin.ofNat _ (x h.choose).val else ω n

theorem w618242 (ω : w131897) (x : ℕ → ZMod q) {n : v642603} (h : ∀ l, v558972 q (ι l) ≠ n) :
    v600458 ι ω x n = ω n := dite_eq_right (not_exists.2 h)

theorem w943156 (hq : 2 ≤ q) (ω : w131897) (x : ℕ → ZMod q) (l : ℕ) :
    v724479 q (ι l) (v600458 ι ω x) = x l := by
  have : NeZero q := ⟨by omega⟩; have e : ∃ l', v558972 q (ι l') = v558972 q (ι l) := ⟨l, rfl⟩
  simp only [v724479, v600458, dite_eq_left e, ι.injective (w957760.1 e.choose_spec), Fin.val_ofNat,
    w613107 hq, Nat.mod_eq_of_lt (ZMod.val_lt (x l)), ZMod.natCast_zmod_val]

theorem w048288 (hq : 2 ≤ q) {ω ω' : w131897} (h : ∀ l, v724479 q (ι l) ω = v724479 q (ι l) ω')
    (h' : ∀ n, (∀ l, v558972 q (ι l) ≠ n) → ω n = ω' n) : ω = ω' := funext fun n => by
  by_cases e : ∃ l, v558972 q (ι l) = n
  exacts [e.choose_spec ▸ (w851228 hq).1 (h _), h' n (not_exists.1 e)]

def pull (f : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : w131897) : w131897 :=
  v600458 ι ω fun l => ev q ι ω (f (single l 1))

theorem w378054 (hq : 2 ≤ q) (f : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : w131897) (a : ℕ →₀ ZMod q) :
    ev q ι (pull ι f ω) a = ev q ι ω (f a) := LinearMap.congr_fun
  (Finsupp.lhom_ext' fun l => LinearMap.ext_ring (by simp [ev, pull, w943156 ι hq]) :
    ev q ι (pull ι f ω) = (ev q ι ω).comp f) a

theorem w402456 (hq : 2 ≤ q) (ω : w131897) : pull ι (1 : Module.End (ZMod q) _) ω = ω :=
  w048288 ι hq (fun l => by rw [← w567384, w378054 ι hq, Module.End.one_apply, w567384])
    fun n hn => w618242 ι ω _ hn

theorem w710825 (hq : 2 ≤ q) (f f' : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : w131897) :
    pull ι (f * f') ω = pull ι f' (pull ι f ω) :=
  w048288 ι hq (fun l => by simp only [← w567384, w378054 ι hq, Module.End.mul_apply])
    fun n hn => by simp only [pull, w618242 ι _ _ hn]

def v089970 (hq : 2 ≤ q) : ((ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) →* Equiv.Perm w131897 where
  toFun g :=
    { toFun := pull ι g.symm.toLinearMap
      invFun := pull ι g.toLinearMap
      left_inv ω := by
        rw [← w710825 ι hq, Module.End.mul_eq_comp, g.symm_comp]; exact w402456 ι hq ω
      right_inv ω := by
        rw [← w710825 ι hq, Module.End.mul_eq_comp, g.comp_symm]; exact w402456 ι hq ω }
  map_one' := Equiv.ext (w402456 ι hq)
  map_mul' g h := Equiv.ext (w710825 ι hq h.symm.toLinearMap g.symm.toLinearMap)

theorem w819199 (hq : 2 ≤ q) (g : (ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) (ω : w131897)
    (a : ℕ →₀ ZMod q) : ev q ι ((v089970 ι hq g).symm ω) a = ev q ι ω (g a) := w378054 ι hq _ ω a

theorem w576310 (hq : 2 ≤ q) (g : (ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) (ω : w131897) {n : v642603}
    (h : ∀ l, v558972 q (ι l) ≠ n) : (v089970 ι hq g).symm ω n = ω n :=
  show pull ι g.toLinearMap ω n = ω n from w618242 ι ω _ h

theorem w331766 (hq : 2 ≤ q) {π : Equiv.Perm w131897} {g : (ℕ →₀ ZMod q) → ℕ →₀ ZMod q}
    (w382262 : ∀ ω a, ev q ι (π.symm ω) a = ev q ι ω (g a))
    (other : ∀ ω n, (∀ l, v558972 q (ι l) ≠ n) → π.symm ω n = ω n) {T : Finset ℕ}
    (w278090 : ∀ l ∉ T, g (single l 1) = single l 1)
    (w305471 : ∀ l ∈ T, (g (single l 1)).support ⊆ T) :
    Renaming π (T.image fun l => v558972 q (ι l)) := by
  classical
  set I := T.image fun l => v558972 q (ι l)
  have hoff : ∀ μ, ∀ n ∉ I, π.symm μ n = μ n := fun μ n hn => by
    by_cases hl : ∃ l, v558972 q (ι l) = n
    · obtain ⟨l, rfl⟩ := hl
      refine (w851228 hq).1 ?_
      rw [← w567384, ← w567384, w382262, w278090 l fun h => hn (Finset.mem_image_of_mem _ h)]
    · exact other μ n fun l h => hl ⟨l, h⟩
  refine ⟨fun ω => Setoid.ker_def.2 (funext fun n => by simpa using (hoff (π ω) n n.2).symm),
    fun ω ω' h => ?_⟩
  rw [w357961.w253013, Setoid.ker_def] at h ⊢
  simp only [funext_iff, Subtype.forall] at h ⊢
  let w982834 : w131897 := fun n => if n ∈ I then π ω' n else π ω n
  have w522396 : π.symm w982834 = ω := funext fun n => by
    by_cases hn : n ∈ I
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
      refine (w851228 hq).1 ?_
      rw [← w567384, w382262, w480998 (ω' := π ω') ι fun k hk => ?_, ← w382262, w567384,
        Equiv.symm_apply_apply]
      · unfold v724479; rw [h _ hn]
      · have w678527 : v558972 q (ι k) ∈ I := Finset.mem_image_of_mem _ (w305471 l hl hk)
        simp only [w982834, w678527, ↓reduceIte]
    · rw [hoff w982834 n hn]; simpa [w982834, hn] using (hoff (π ω) n hn).symm
  intro m hm
  simpa [w982834, hm] using
    (congrFun (show w982834 = π ω by rw [← w522396, Equiv.apply_symm_apply]) m).symm

end w357961.w080701.w975521
