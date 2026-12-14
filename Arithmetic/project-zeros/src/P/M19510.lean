module
public import P.M82553
public import P.M13231
public import P.M89846
public import P.M05742
public import P.M24116
public import P.M62594

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w108736.w911355

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.w209100 w920300.Filter w920300.Filter.w052702

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r n : ℕ}

theorem w614336 {a b : w228079 r} (ha : w192414 n a) (hb : w192414 n b) : w192414 n (a + b) := by
  intro i
  obtain ⟨w845128, ⟨A, hA⟩, w015032, w276667⟩ := ha i
  obtain ⟨w841755, ⟨B, hB⟩, w271599, w965372⟩ := hb i
  refine ⟨fun m => (w845128 m).add (w841755 m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (w015032 m μ) (w271599 m μ), fun m hm => ?_⟩
  funext μ
  simp [Pi.add_apply, w276667 m hm, w965372 m hm]

theorem w863130 {κ : ℕ} {Z : w131897 → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (k : Fin κ) {y : W.M.F}
    (h : v050344 (fun ω => Z ω k) y) : v050344 Z y :=
  h.mono fun _ _ hω => congrFun hω k

theorem w811671 {κ : ℕ} {Z : w131897 → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (w512847 : w369767 Z)
    {a : w228079 r} (ha : w192414 n a) (s : Finset (Fin κ)) (w : v617641) :
    w406324 (w381257 s fun k => w497057 S n a (fun ω => Z ω k) w) := by
  refine v050344.w982659 ?_ w512847.1
  have key : ∀ l : List (Fin κ),
      v050344 Z ((l.map fun k => w497057 S n a (fun ω => Z ω k) w).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => exact fun g _ => w834850 g
    | cons k l ih =>
      exact w883580.Cone.w783751 (w863130 k (w119199 S ha (w920300.v493898.w008961.w684230 w512847 k) w)) ih
  exact key s.toList

theorem w513813 {κ : ℕ} {Z : w131897 → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (w512847 : w369767 Z) {a : w228079 r}
    (ha : w192414 n a) (k : Fin κ) (w : v617641) :
    w275559 S n a Z w = w497057 S n a (fun ω => Z ω k) w ⊞₂
      w381257 (Finset.univ.erase k) fun k' => w497057 S n a (fun ω => Z ω k') w := by
  classical
  obtain ⟨ℒ, w900957, hmem, -⟩ := w685658.w177301 S w512847 w
  unfold w275559
  conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ k)]
  exact w883580.Cone.w231364.w232322 w900957 (Finset.notMem_erase k _) fun i _ => hmem a ha i

end w920300.Filter.w108736.w911355

namespace w920300.Filter.w108736

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.w209100 w920300.Filter w920300.Filter.w052702

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r n : ℕ}

theorem w920361 (hW : w883580.w356041) (hp : 7 ≤ p) (hn : 1 ≤ n)
    {κ : ℕ} {Z : w131897 → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (w512847 : w369767 Z)
    {f g : (ZMod p)[X]} {e : Fin 3 → ℕ} {t : v617641} (w125360 : w688599 p f g e t)
    {σ : w228079 r} (hσ : w192414 n σ) (w097013 : w948984 p σ)
    (y y₀ : Fin 3 → w228079 r) (hy : ∀ v, w192414 n (y v)) (w726112 : ∀ v, w518834 p (y v))
    (hy₀ : ∀ v, w192414 n (y₀ v)) (w516450 : ∀ v, w518834 p (y₀ v))
    (w328243 : ∀ v, w118923 p (fun μ => ((e v : ℝ) * μ).toNNReal) (y v)) (hy0 : ∀ v, e v = 0 → y v = 0) :
    (κ : ℝ) * (∑ v, (w183652 p n (y v) σ + w362081 p n (y₀ v) σ) - (w555703 f g : ℝ) * w852782 p n σ) ≤
      w530770 (v812354 p (w747023 p) (fun x => w275559 S n (y (w812163 p x) + y₀ (w812163 p x)) Z (v253188 (w812163 p x))) (v617641.v500975 p (some 0)))
        (w275559 S n σ Z t) := by
  classical
  obtain ⟨hfg, hδ, hfix, ht⟩ := w125360
  obtain ⟨z, hz⟩ : ∃ z, z = v812354 p (w747023 p)
      (fun x => w275559 S n (y (w812163 p x) + y₀ (w812163 p x)) Z (v253188 (w812163 p x))) (v617641.v500975 p (some 0)) := ⟨_, rfl⟩
  rw [← hz]
  have w315725 : ∀ v, w192414 n (y v + y₀ v) := fun v => w911355.w614336 (hy v) (hy₀ v)
  have w150941 : ∀ k : Fin κ, ∑ v, (w183652 p n (y v) σ + w362081 p n (y₀ v) σ) - (w555703 f g : ℝ) * w852782 p n σ ≤
      w530770 z (w497057 S n σ (fun ω => Z ω k) t) := by
    intro k
    have w806963 : w369767 fun ω => Z ω k := w920300.v493898.w008961.w684230 w512847 k
    have key := w684937 S hW hn w806963 hσ w097013 f g hfg hδ (w747023 p) (fun x => e (w812163 p x))
      (fun x hx hex => by
        have h := hfix (w812163 p x) hex
        rwa [w685658.w013365 hx] at h)
      (fun x => y (w812163 p x)) (fun x => y₀ (w812163 p x)) (fun _ => hy _) (fun _ hx => hy0 _ hx)
      (fun _ => hy₀ _) (fun _ => w516450 _) (fun x i l μ hμ _ => w328243 (w812163 p x) i l μ hμ)
      (w685658.w763850 p) (w685658.w763850 p) w685658.w152951 w685658.w152951
      (fun _ _ => w726112 _)
      (fun x => w381257 (Finset.univ.erase k) fun k' =>
        w497057 S n (y (w812163 p x) + y₀ (w812163 p x)) (fun ω => Z ω k') (w685658.w763850 p x))
      (fun _ => w911355.w811671 S w512847 (w315725 _) _ _) (some 0) t ht
    rw [w685658.w923632 (fun v => w183652 p n (y v) σ + w362081 p n (y₀ v) σ)] at key
    refine key.trans (le_of_eq ?_)
    congr 1
    rw [hz]
    apply w996528
    intro x hx
    have hnx : w685658.w763850 p x = v253188 (w812163 p x) := by
      unfold w685658.w763850
      rw [if_pos hx]
    rw [hnx, w911355.w513813 S w512847 (w315725 _) k, w758648 S (hy _) (hy₀ _) w806963]
  calc (κ : ℝ) * (∑ v, (w183652 p n (y v) σ + w362081 p n (y₀ v) σ) - (w555703 f g : ℝ) * w852782 p n σ)
      = ∑ _k : Fin κ, (∑ v, (w183652 p n (y v) σ + w362081 p n (y₀ v) σ) - (w555703 f g : ℝ) * w852782 p n σ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ k : Fin κ, w530770 z (w497057 S n σ (fun ω => Z ω k) t) := Finset.sum_le_sum fun k _ => w150941 k
    _ ≤ w530770 z (w275559 S n σ Z t) := w667358 z Finset.univ fun k => w497057 S n σ (fun ω => Z ω k) t

end w920300.Filter.w108736
