module

public import P.M69870
public import P.M65303
public import P.M01645
public import P.M90746
import P.M49789
import P.M60858
import P.M52599

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w357961.w080701 w357961.w560388 w903466 w904492 w883580.Cone

open Classical in
private theorem w000348 {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)} (N : Finset (OnePoint (ZMod p)))
    (z : OnePoint (ZMod p) → M.F) {v : OnePoint (ZMod p)} (w573381 : v ∉ N) (u : M.F) (r : OnePoint (ZMod p)) :
    w225675 (v812354 p N z r) ^ 2 + 2 * w628217.v748064 (v343061 (K := w702044 p) p v) u (w784561 N z) ≤
      w225675 (v812354 p (insert v N) (Function.update z v u) r) ^ 2 := by
  have H := w739140 N z
  have H' := w739140 (insert v N) (Function.update z v u)
  have hs := H'.w822533 H.fin
  have hsum : ∑ w ∈ insert v N, w628217.v748064 (v343061 (K := w702044 p) p w) (Function.update z v u w) (w784561 N z) =
      w628217.v748064 (v343061 (K := w702044 p) p v) u (w784561 N z) + ∑ w ∈ N, w628217.v748064 (v343061 (K := w702044 p) p w) (z w) (w784561 N z) := by
    have w220781 : ∑ w ∈ N, w628217.v748064 (v343061 (K := w702044 p) p w) (Function.update z v u w) (w784561 N z) =
        ∑ w ∈ N, w628217.v748064 (v343061 (K := w702044 p) p w) (z w) (w784561 N z) :=
      Finset.sum_congr rfl fun w hw => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hw w573381)]
    rw [Finset.sum_insert w573381, Function.update_self, w220781]
  have he := H.eq
  unfold w628217.w943908 at hs he
  rw [Finset.sum_map] at hs he
  simp only [w714229.w737623] at hs he
  rw [hsum] at hs
  have h1 : w225675 (v812354 p N z r) = w225675 (w784561 N z) := by rw [← w336367 N z r, w628217.w528274]
  have h2 : w225675 (v812354 p (insert v N) (Function.update z v u) r) =
      w225675 (w784561 (insert v N) (Function.update z v u)) := by
    rw [← w336367 _ _ r, w628217.w528274]
  rw [h1, h2]
  nlinarith [sq_nonneg (dist (w784561 N z) (w784561 (insert v N) (Function.update z v u)))]

private theorem w684650 {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)} (N : Finset (OnePoint (ZMod p)))
    {z z' : OnePoint (ZMod p) → M.F} (h : ∀ v ∈ N, z v = z' v) : w784561 N z = w784561 N z' := by
  have hd := (w739140 N z).v591684 (w739140 N z')
  rw [Finset.sum_map] at hd
  simp only [w714229.w737623] at hd
  rw [Finset.sum_eq_zero fun v w573381 => by rw [h v w573381, dist_self]] at hd
  exact dist_le_zero.1 hd

private theorem w259887 {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → w131897 → ZMod (p ^ n)} (hE : w369767 fun ω α => E α ω) {i j : σ} (hij : i ≠ j) (c : ZMod (p ^ n)) :
    w369767 fun ω α => w026286 E i j c α ω := by
  let g : (σ → ZMod (p ^ n)) →+ (σ → ZMod (p ^ n)) :=
    { toFun := fun y => Function.update y i (y i + c * y j)
      map_zero' := by
        funext α
        by_cases h : α = i <;> simp [h]
      map_add' := fun y y' => by
        funext α
        by_cases h : α = i <;> (simp [h]; try ring) }
  have hg : Function.Surjective g := fun y => ⟨Function.update y i (y i - c * y j), by
    funext α
    by_cases h : α = i
    · subst h
      simp [g, Function.update_of_ne hij.symm]
    · simp [g, Function.update_of_ne h]⟩
  have h := hE.comp (w904530 g hg)
  convert h using 1
  funext ω α
  by_cases h' : α = i
  · subst h'
    simp [w026286, g]
  · simp [w026286, g, Function.update_of_ne h']

private theorem w604180 {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → w131897 → ZMod (p ^ n)} (hE : w369767 fun ω α => E α ω) {i j : σ} (hij : i ≠ j) :
    w369767 (v908891 (E i) (E j)) :=
  hE.comp (w904530 ((Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) i).prod
    (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) j)) fun q =>
      ⟨Function.update (fun _ => q.2) i q.1, Prod.ext (by simp) (by simp [Function.update_of_ne hij.symm])⟩)

private theorem w100786 {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W}
    (S : w357961.w560388.w911996 D) {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {i j : σ}
    {b : σ → ℕ → ℝ → ℝ≥0} (hb : ∀ α, w849085 n (b α)) (hij : i ≠ j) {E : σ → w131897 → ZMod (p ^ n)}
    (hE : w369767 fun ω α => E α ω) (x : ZMod p) :
    w072395 (w839212 S n b E i j) (x : OnePoint (ZMod p)) =
      w372404 S n (b i) (b j) (E i) (E j) (x : OnePoint (ZMod p)) ⊞₂
        v896483 S n (fun α : {α // ¬(α = i ∨ α = j)} => b α.1) (fun ω α => E α.1 ω) := by
  set c : ZMod (p ^ n) := ((x.val : ℤ) : ZMod (p ^ n)) with hc
  have hF := w259887 hE hij c
  obtain ⟨ℒ, w900957, hmem, -, -⟩ := S.w500293 (E := fun α ω => w026286 E i j c α ω) hF
  set u : σ → W.M.F := fun α => w255659 S n (b α) fun ω => w026286 E i j c α ω with w428303
  have hu : ∀ α, u α ∈ ℒ := fun α => hmem α _ (w616143 S (hb α))
  let P : σ → Prop := fun α => ¬(α = i ∨ α = j)
  have huniv : (Finset.univ : Finset σ) =
      insert i (insert j ((Finset.univ : Finset {α // P α}).map (Function.Embedding.subtype P))) := by
    ext α
    by_cases h1 : α = i <;> by_cases h2 : α = j <;> simp [P, h1, h2]
  have hj : j ∉ (Finset.univ : Finset {α // P α}).map (Function.Embedding.subtype P) := by simp [P]
  have hi : i ∉ insert j ((Finset.univ : Finset {α // P α}).map (Function.Embedding.subtype P)) := by
    simp [P, hij]
  have w833458 : w072395 (w839212 S n b E i j) (x : OnePoint (ZMod p)) = w381257 Finset.univ u := rfl
  have hui : u i = w255659 S n (b i) (w339665 (E i) (E j) (x : OnePoint (ZMod p))) := by
    have : (fun ω => w026286 E i j c i ω) = w339665 (E i) (E j) (x : OnePoint (ZMod p)) := by
      funext ω
      simp [w026286, w339665, c]
    simp only [u, this]
  have w575102 : u j = w255659 S n (b j) (E j) := by
    simp only [u, w026286, Function.update_of_ne hij.symm]
  have w860678 : (fun a : {α // P α} => u ((Function.Embedding.subtype P) a)) = fun a : {α // P α} => w255659 S n (b a.1) fun ω => E a.1 ω := by
    funext a
    have ha : a.1 ≠ i := fun h => a.2 (Or.inl h)
    simp only [Function.Embedding.subtype_apply, u, w026286, Function.update_of_ne ha]
  rw [w833458, huniv, w665105 w900957 hi (fun α _ => hu α), w665105 w900957 hj (fun α _ => hu α),
    w900957.w200271 _ (fun α _ => hu _), ← w900957.v084743 (hu i) (hu j) (w900957.w298875 fun α _ => hu _), w860678, hui, w575102]
  rfl


variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w357961.w560388.w911996 D)
  {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] (i j : σ)
  (b : σ → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

open Classical in
theorem w427848 (hW : w356041) (hij : i ≠ j) (hb : ∀ α, w849085 n (b α))
    (hint : ∀ m, ∀ μ ∈ v383305 p, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (hd : ∀ m, ∀ μ ∈ v383305 p, b i m μ = b j m μ ∨
      (2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ))
    (w814082 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (E : σ → w131897 → ZMod (p ^ n)) (hE : w369767 fun ω α => E α ω)
    {v : OnePoint (ZMod p)} (w573381 : v ∉ N) {L L' : w131897 → ZMod (p ^ n)} (hF : w999350 (E i) (E j) v L L')
    {Δ' : Type} {Z' : w131897 → Δ'} (hZ' : Indep L Z') (A : Finset σ) (w908940 : i ∉ A) (w128235 : j ∉ A)
    (hA : ∀ α ∈ A, ∃ (Δ : Type) (w475426 : w131897 → Δ), Indep (E α) w475426 ∧ w704569 (v908891 L Z') (v908891 (E α) w475426) ∧
      w704569 (v908891 (E α) w475426) (v908891 L Z'))
    (t : ℝ≥0) (r : OnePoint (ZMod p)) :
    w225675 (v812354 p N (w072395 (w839212 S n b E i j)) r) ^ 2 +
            2 * (t * v296260 p n (w994188 N (fun _ => b i) fun _ => b j) +
              ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (w441589 N ((fun _ => b i) - fun _ => b j) m))
                (w883580.v036057 p fun μ => min t μ.toNNReal) +
              N.card * t * ∑ α ∈ A, v296260 p n (b α) -
              3 * t * w188621 p n N (fun _ => b i) (fun _ => b j) / (N.card - 2)) ≤
      w225675 (v812354 p (insert v N) (Function.update (w072395 (w839212 S n b E i j)) v
        (t • w851296 W (v908891 L Z'))) r) ^ 2 := by
  classical
  set P : σ → Prop := fun α => ¬(α = i ∨ α = j) with hP
  set w430761 : w131897 → {α // P α} → ZMod (p ^ n) := fun ω α => E α.1 ω with w509380
  set y₀ : W.M.F := v896483 S n (fun α : {α // P α} => b α.1) w430761 with w905624
  have w045871 : w369767 (v908891 (E i) (E j)) := w604180 hE hij
  have w336062 : w369767 w430761 := (w263571 hE fun α => α = i ∨ α = j).snd
  have hind : Indep (v908891 (E i) (E j)) w430761 := by
    refine w133732 hE (fun α => α = i ∨ α = j) (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · simp only [v908891, h i (Or.inl rfl), h j (Or.inr rfl)]
    · funext a
      exact h a.1 a.2
  have w457901 : ∀ α : {α // P α}, w849085 n (b α.1) := fun α => hb α.1
  have hy₀ : w521195 y₀ ∧ v050344 w430761 y₀ := ⟨(w339247 S w457901).w252960 w430761 w336062, w320221 S w457901 w336062⟩
  have w686054 := (w943350 (N := N) hW (hb i) (hb j) hint hk hd).1
  have hC := w898340 S (a := fun _ => b i) (c := fun _ => b j) hW (fun _ => hb i) (fun _ => hb j)
    (fun _ => hint) w686054 hk w045871 hind hy₀ w573381 hF t hZ'
  have w459568 : w110420 S n N (fun _ => b i) (fun _ => b j) y₀ (E i) (E j) =
      w784561 N (w072395 (w839212 S n b E i j)) := by
    refine w684650 N fun w hw => ?_
    induction w using OnePoint.rec with
    | infty => exact absurd hw w814082
    | coe x => exact (w100786 S hb hij hE x).symm
  have w169087 := w000348 N (w072395 (w839212 S n b E i j)) w573381 (t • w851296 W (v908891 L Z')) r
  have hip : ∑ α ∈ A, v296260 p n (b α) ≤ w530770 (w851296 W (v908891 L Z')) y₀ := by
    have w189426 : Loc (v908891 L Z') := Loc.v908891 hZ'.1 hZ'.2.1
    have w243587 : w406324 (w851296 W (v908891 L Z')) := (w866599 w189426).w982659 w189426
    have w413653 : ∀ α, w369767 (E α) := fun α => ((w834876 (E := E)).1 hE).1 α
    set g : {α // P α} → ℝ := fun a => w530770 (w851296 W (v908891 L Z')) (w255659 S n (b a.1) fun ω => E a.1 ω) with hg
    have hg0 : ∀ a, 0 ≤ g a := fun a => by
      simp only [hg]
      rw [w044525]
      exact w086207 S (hb a.1) (w413653 a.1) w243587
    have hgA : ∀ a : {α // P α}, a.1 ∈ A → g a = v296260 p n (b a.1) := by
      intro a ha
      obtain ⟨Δ, w475426, w144125, h1, h2⟩ := hA a.1 ha
      simp only [hg]
      rw [w715882 h1 h2]
      exact w186632 S (hb a.1) (w413653 a.1) w144125
    have hsub : ∑ α ∈ A, v296260 p n (b α) = ∑ a ∈ A.subtype P, g a := by
      rw [Finset.sum_congr rfl fun a ha => hgA a (Finset.mem_subtype.1 ha),
        Finset.sum_subtype_eq_sum_filter (fun α => v296260 p n (b α)),
        Finset.filter_true_of_mem fun α hα => ?_]
      rintro (h | h)
      · exact w908940 (h ▸ hα)
      · exact w128235 (h ▸ hα)
    rw [hsub]
    refine (Finset.sum_le_univ_sum_of_nonneg hg0).trans ?_
    exact w667358 _ Finset.univ _
  rw [w459568] at hC
  have w532320 : (0 : ℝ) ≤ N.card * t := by positivity
  have := mul_le_mul_of_nonneg_left hip w532320
  linarith

end w883580
