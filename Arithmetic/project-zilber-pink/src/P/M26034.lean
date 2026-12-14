module
public import P.M76167
public import P.M33698
public import P.M27767

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

theorem w382996 {A : v746865} {σ : Type} (s : Finset σ) (u : σ → A.M.F) (hu : ∀ i ∈ s, (u i).v463997 = 0) :
    (w381257 s u).v463997 = 0 := by
  unfold w381257
  have key : ∀ l : List σ, (∀ i ∈ l, (u i).v463997 = 0) → ((l.map u).foldr (· ⊞₂ ·) 0).v463997 = 0 := by
    intro l hl
    induction l with
    | nil =>
      show (0 : A.M.F).v463997 = 0
      rw [← w903466.v720974 (0 : A.M.F), w560912.w064075]
      simp
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [w560912.w115079, hl a List.mem_cons_self, ih fun i hi => hl i (List.mem_cons_of_mem _ hi), add_zero]
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

namespace w169977
variable (L : w169977)

theorem w121298 (w : w178017) {sc : w816080} {g : w566519} {Lp : ℕ} (t : v298554 g Lp) {c : ℕ} {G₀ e₀ ε₀ : ℝ}
    (hF : L.w077896 c sc g t G₀ e₀ ε₀) (hnpos : 0 < L.n)
    (w611616 : ∀ r k, w.w223076 sc.ω (L.w990750 k) sc.n (t.trunc r).w321324 G₀ G₀ e₀ sc.τ ε₀)
    (Z : ∀ k, w131897 → ZMod (L.w990750 k)) (w512847 : ∀ k < L.n, w369767 (Z k)) (V : Fin L.n → w131897 → ℤ)
    (hV : ∀ k : Fin L.n, V k = w136914 (Z k)) :
    w.w937997 sc (fun α : Fin L.n => (t.trunc (L.n - α)).w321324) V
      (w381257 (Finset.range L.n) fun k => (w611616 (L.n - k) k).Y (Z k)) := by
  classical
  have hε₀ : 0 ≤ ε₀ :=
    le_trans (Finset.sum_nonneg fun P _ => sc.ω.nonneg P) ((w611616 (L.n - 0) 0).names (Z 0) (w512847 0 hnpos))
  have hN : (L.n : ℝ) + 1 ≤ Real.exp sc.T := by
    have := hF.card_le
    have := Real.add_one_le_exp sc.T
    linarith
  let a : Fin L.n → ℕ → ℝ → ℝ≥0 := fun α => (t.trunc (L.n - α)).w321324
  let e : ℕ → Fin L.n := fun k => if h : k < L.n then ⟨k, h⟩ else ⟨0, hnpos⟩
  have he : ∀ k (hk : k < L.n), e k = ⟨k, hk⟩ := fun k hk => dif_pos hk
  let J : ∀ k, w.w223076 sc.ω (L.w990750 k) sc.n (a (e k)) G₀ G₀ e₀ sc.τ ε₀ := fun k => w611616 (L.n - (e k : ℕ)) k
  have w167635 : (w381257 (Finset.range L.n) fun k => (J k).Y (Z k)) =
      w381257 (Finset.range L.n) fun k => (w611616 (L.n - k) k).Y (Z k) := by
    refine w660159 _ fun k hk => ?_
    show (w611616 (L.n - (e k : ℕ)) k).Y (Z k) = _
    rw [he k (Finset.mem_range.1 hk)]
  have hcard : (Finset.range L.n).card ≤ L.n + 1 := by
    rw [Finset.card_range]
    omega
  have hinj : ∀ i ∈ Finset.range L.n, ∀ j ∈ Finset.range L.n, e i = e j → i = j := by
    intro i hi j hj hij
    rw [he i (Finset.mem_range.1 hi), he j (Finset.mem_range.1 hj)] at hij
    exact congrArg Fin.val hij
  have ha0 : ∀ α, (∀ i ∈ Finset.range L.n, e i ≠ α) → a α = 0 := fun α hα =>
    absurd (he α α.2) (hα α (Finset.mem_range.2 α.2))
  have ha : ∀ α, w849085 sc.n (a α) := fun α => t.w303357 ((Nat.sub_le _ _).trans hF.w804391)
  have hZ' : ∀ k ∈ Finset.range L.n, w369767 (Z k) := fun k hk => w512847 k (Finset.mem_range.1 hk)
  have hV' : ∀ k ∈ Finset.range L.n, V (e k) = w136914 (Z k) := by
    intro k hk
    rw [he k (Finset.mem_range.1 hk)]
    exact hV ⟨k, Finset.mem_range.1 hk⟩
  have h1 : ((L.n + 1 : ℕ) : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10 := by push_cast; linarith [hF.share]
  have h2 : 60 * ((L.n + 1 : ℕ) : ℝ) * e₀ ≤ sc.e := by push_cast; linarith [hF.w880505]
  have h3 : ((L.n + 1 : ℕ) : ℝ) ≤ Real.exp sc.T := by push_cast; linarith
  have h4 : 10 ^ 5 * ((L.n + 1 : ℕ) : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G := by push_cast; linarith [hF.w137594]
  have key := w.w789799 (sc := sc) (Finset.range L.n) hcard (by omega) e hinj a ha0 ha J hε₀ Z hZ' V hV'
    hF.w694187 h1 h2 hF.w001496 hF.w198360 h3 h4
  rw [w167635] at key
  exact key

theorem w687698 (w : w178017) {sc : w816080} {g : w566519} {Lp : ℕ} (t : v298554 g Lp) {c : ℕ} {G₀ e₀ ε₀ : ℝ}
    (hF : L.w077896 c sc g t G₀ e₀ ε₀) (hnpos : 0 < L.n)
    (w611616 : ∀ r k, w.w223076 sc.ω (L.w990750 k) sc.n (t.trunc r).w321324 G₀ G₀ e₀ sc.τ ε₀) (γ γ₀ : w328301)
    (hγ : ∀ k < L.n, w205776 γ (L.X k) = v156606 (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * w136914 L.R ω)
    (w730233 : ∀ k < L.n, v780494 (fun ω => w136914 (w205776 γ₀ (v156606 (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * w136914 L.R ω)) ω ≠
      L.small (w136914 L.R) k ω) ≤ L.n / (L.u : ℝ)) :
    dist (w381257 (Finset.range L.n) fun k => (w611616 (L.n - k) k).Y (w205776 γ₀ (w205776 γ (L.X k))))
      (w381257 (Finset.range L.n) fun k => (w611616 (L.n - k) k).Y (w398963 (L.w990750 k) (L.small (L.w603930 1) k))) ≤ 20 * sc.e := by
  classical
  have w341318 : L.w603930 1 = w136914 L.R := by
    funext ω
    simp [w603930]
  have w932147 := L.w121298 w t hF hnpos w611616 (fun k => w205776 γ₀ (w205776 γ (L.X k)))
    (fun k hk => ((L.w522353 hk).w205776 γ).w205776 γ₀) (fun α => w136914 (w205776 γ₀ (w205776 γ (L.X α)))) (fun α => rfl)
  have w707494 := L.w121298 w t hF hnpos w611616 (fun k => w398963 (L.w990750 k) (L.small (L.w603930 1) k))
    (fun k hk => L.w125368 (Or.inr rfl) hk) (fun α => L.small (L.w603930 1) α)
    (fun α => (L.w554645 (Or.inr rfl) α.2).symm)
  have hu : (0 : ℝ) < L.u := by exact_mod_cast pow_pos L.q₀.2.pos L.b
  have w078937 : 8 * ((L.n : ℝ) + 1) ≤ sc.τ * L.u := (div_le_iff₀ hu).1 hF.w432583
  refine w178017.w937997.v591684 w w932147 w707494 (fun α => ?_) (fun P hP => ?_)
  · have h := w730233 α α.2
    rw [← hγ α α.2, ← w341318] at h
    refine h.trans ?_
    rw [div_le_iff₀ hu]
    linarith
  · obtain ⟨E₀, w102753, w436371⟩ := L.w162468 (k := L.n) le_rfl ((P : ℕ) ^ sc.n)
    let res : (Fin (L.n + 1) → ZMod ((P : ℕ) ^ sc.n)) →+ (Fin L.n → ZMod ((P : ℕ) ^ sc.n)) :=
      { toFun := fun f => f ∘ Fin.castSucc, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hres : Function.Surjective res := fun g₀ =>
      ⟨Fin.snoc (α := fun _ => ZMod ((P : ℕ) ^ sc.n)) g₀ 0, funext fun i => by simp [res]⟩
    have hU : w369767 (fun ω (α : Fin L.n) => E₀ ω (Fin.castSucc α)) := w102753.comp (w904530 res hres)
    refine ⟨fun α => w205776 γ₀ (w205776 γ fun ω => E₀ ω (Fin.castSucc α)), (hU.w205776 γ).w205776 γ₀, fun α => ?_⟩
    let A : w131897 → Prop := fun ω => E₀ ω (Fin.castSucc α) ≠ w398963 _ (w136914 (L.X α)) ω
    have hA : Loc A := by
      have h1 : Loc (fun ω => E₀ ω (Fin.castSucc α)) := Loc.comp w102753.1 (fun f => f (Fin.castSucc α))
      have h2 : Loc (w398963 ((P : ℕ) ^ sc.n) (w136914 (L.X α))) :=
        Loc.comp (L.w522353 α.2).1 (fun x => ((x.val : ℤ) : ZMod ((P : ℕ) ^ sc.n)))
      exact Loc.comp (Loc.v908891 h1 h2) (fun p => p.1 ≠ p.2)
    have hpr : v780494 (fun ω => w205776 γ₀ (w205776 γ fun ω => E₀ ω (Fin.castSucc α)) ω ≠
        w398963 _ (w136914 (w205776 γ₀ (w205776 γ (L.X α)))) ω) = v780494 A := by
      show v780494 (w205776 γ₀ (w205776 γ A)) = v780494 A
      rw [w428642 γ₀ (hA.w205776 γ), w428642 γ hA]
    rw [hpr]
    have hmono : v780494 A ≤ v780494 (fun ω => ∃ j : Fin (L.n + 1), (j : ℕ) ≠ L.n ∧
        E₀ ω j ≠ w398963 ((P : ℕ) ^ sc.n) (L.w299127 L.n j) ω) := by
      unfold v780494
      refine MeasureTheory.measureReal_mono ?_
      intro ω hω
      refine ⟨Fin.castSucc α, by simp only [Fin.coe_castSucc]; exact Nat.ne_of_lt α.2, ?_⟩
      have e1 : L.w299127 L.n (Fin.castSucc α) = w136914 (L.X α) := by
        simp only [w299127, Fin.coe_castSucc, if_pos α.2]
      rw [e1]
      exact hω
    refine hmono.trans (w436371.trans ?_)
    have hq₀ : (1 : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) := by exact_mod_cast L.q₀.2.one_lt.le
    have hB : ((L.q₀ : ℕ) : ℝ) ^ L.b₁ ≤ (L.B₀ : ℝ) := by
      push_cast [w169977.B₀]
      exact pow_le_pow_right₀ hq₀ (by have := L.w903563; omega)
    have w480655 : 0 < ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := pow_pos (by linarith) _
    have hm : (((P : ℕ) ^ sc.n : ℕ) : ℝ) = ((P : ℕ) : ℝ) ^ sc.n := by push_cast; ring
    have t1 : 2 * ((L.n : ℝ) + 1) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / L.B₀ ≤
        2 * ((L.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by
      rw [hm]
      exact div_le_div_of_nonneg_left (by positivity) w480655 hB
    have t2 : 2 * ((L.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ =
        (4 * ((L.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁) / 2 := by ring
    have w823203 : ((L.n : ℝ) + 1) / L.u ≤ sc.τ / 8 := by
      rw [div_le_iff₀ hu]
      linarith
    have hh := hF.w059889 P hP
    have := sc.w282656
    linarith

end w169977
end w883580
