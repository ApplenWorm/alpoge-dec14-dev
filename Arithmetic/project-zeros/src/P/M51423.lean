module

public import P.M38783
public import P.M04735
public import P.M51577
public import P.M12603
public import P.M65160
public import P.M10057
public import P.M48617

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v493898

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857

open Classical in
theorem w805757 (w : w883580.w178017) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n r : ℕ} (hn : 1 ≤ n)
    (hrp : r < (P : ℕ)) {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅] {Z : w131897 → 𝔅 → Fin (r + 1) → ZMod ((P : ℕ) ^ n)}
    (w512847 : w369767 Z) {a : ℝ≥0} (ha : 0 < a) (b c : 𝔅 → ℕ → ℝ → ℝ≥0) (hb : ∀ β, w883580.w849085 n (b β))
    (hc : ∀ β, w883580.w849085 n (c β)) (hb01 : ∀ β j μ, b β j μ = 0 ∨ b β j μ = 1)
    (hbs : ∀ β j μ, b β j μ ≠ 0 → μ ∈ v383305 (P : ℕ) ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ β j μ, b β j μ + c β (j + 1) μ ≤ c β j μ) (z : OnePoint (w637941 P) → (w.A.res P).M.F)
    (hz : ∀ v : Fin 3, z ((((v.val + 1 : ℕ) : ℤ) : w637941 P) : OnePoint (w637941 P)) =
      w.v896483 P n (fun x : 𝔅 × Fin (r + 1) => (a • w631223 r (b x.1) (c x.1)) x.2)
        fun x ω => w786356 (((v.val + 1 : ℕ) : ℤ) : ZMod ((P : ℕ) ^ n)) (Z ω x.1) x.2) (s : ℤ) :
    w926984 (P : ℕ) (Finset.univ.image fun v : Fin 3 => ((((v.val + 1 : ℕ) : ℤ) : w637941 P) : OnePoint (w637941 P))) z
        (((s : w637941 P)) : OnePoint (w637941 P)) =
      w.v896483 P n (fun x : 𝔅 × Fin (r + 1) => ((3 * a) • w604572 r a (b x.1) (c x.1)) x.2)
        fun x ω => w786356 ((s : ℤ) : ZMod ((P : ℕ) ^ n)) (Z ω x.1) x.2 := by
  haveI := (w.core P).dense
  set S := w.sys P h7 with hS
  set cc : Fin 3 → ℤ := fun v => ((v.val + 1 : ℕ) : ℤ) with hcc
  have w169846 : 3 < (P : ℕ) := by omega
  have w107972 : ∀ v : Fin 3, ((cc v : ℤ) : ZMod (P : ℕ)).val = v.val + 1 := fun v => by
    simp only [hcc, Int.cast_natCast]
    exact ZMod.val_natCast_of_lt (by omega)
  have w860387 : Function.Injective fun v => ((cc v : ℤ) : ZMod (P : ℕ)) := fun i j h => by
    have := congrArg ZMod.val h
    simp only [w107972] at this
    exact Fin.ext (by omega)
  have w982931 : Function.Injective fun v => ((cc v : ℤ) : AlgebraicClosure (ZMod (P : ℕ))) := fun i j h => by
    apply w860387
    apply (algebraMap (ZMod (P : ℕ)) (AlgebraicClosure (ZMod (P : ℕ)))).injective
    simpa [map_intCast] using h
  set X : ℤ → (w.core P).W'.M.F := fun t =>
    w381257 Finset.univ fun β => w085783 S n (a • w631223 r (b β) (c β)) (fun ω => Z ω β) t with hX
  have w663348 : ∀ v : Fin 3, z ((((v.val + 1 : ℕ) : ℤ) : w637941 P) : OnePoint (w637941 P)) = (w.core P).v133105 (X (cc v)) := by
    intro v
    rw [hz v]
    exact w141530.w738122 w P h7 w512847 _ (fun β => w141530.w827942 a (hb β) (hc β)) (cc v)
  have h1 : w926984 (P : ℕ) (Finset.univ.image fun v : Fin 3 => ((((v.val + 1 : ℕ) : ℤ) : w637941 P) : OnePoint (w637941 P)))
      z (((s : w637941 P)) : OnePoint (w637941 P)) = w357961.w080701.w512847 (P : ℕ) cc (fun v => (w.core P).v133105 (X (cc v))) s := by
    unfold w357961.w080701.w512847
    apply w771558
    intro u hu
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
    have hex : ∃ i', ((cc i' : w637941 P) : OnePoint (w637941 P)) = ((((i.val + 1 : ℕ) : ℤ) : w637941 P) : OnePoint (w637941 P)) :=
      ⟨i, rfl⟩
    rw [dif_pos hex, w663348 i]
    have hi : hex.choose = i := w982931 (OnePoint.coe_injective hex.choose_spec)
    rw [hi]
  have h2 := w883580.w233226 (w.core P) cc w982931 (fun v => X (cc v)) s
  have w605118 : w357961.w080701.w502244.v259673 (P : ℕ) cc = {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3} := by
    ext u
    simp only [w357961.w080701.w502244.v259673, w357961.w080701.w502244.v272779, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Fin.exists_fin_succ, Fin.exists_fin_zero, hcc]
    norm_num
    tauto
  have h3 : w357961.w080701.w512847 (P : ℕ) cc (fun v => X (cc v)) s =
      v812354 (P : ℕ) {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3} (fun v => X (w935304 v))
        (OnePoint.some (s : ZMod (P : ℕ))) := by
    rw [w357961.w080701.w502244.w024930 (w := fun v => X (w935304 v)) (fun i => ?_) s, w605118]
    all_goals first
      | rfl
      | (show X (w935304 (((cc i : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) = X (cc i)
         congr 1
         change (((cc i : ℤ) : ZMod (P : ℕ)).val : ℤ) = cc i
         rw [w107972 i])
  have h4 := w767866 S w.w012600 hn w169846 hrp w512847 ha b c hb hc hb01 hbs hcb s
  rw [h1, ← h2, h3, h4]
  exact (w141530.w738122 w P h7 w512847 _
    (fun β => w141530.w763489 ha (hb β) (hc β) (hb01 β) fun j μ h => ⟨(hbs β j μ h).2.1, (hbs β j μ h).2.2⟩) s).symm

end w920300.v493898
