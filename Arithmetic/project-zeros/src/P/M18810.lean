module
public import P.M73815
public import P.M52907
public import P.M67075
public import P.M96553
public import P.M99724
public import P.M94378
public import P.M62551
public import P.M81169
public import P.M14974
public import P.M74183
public import P.M07926
public import P.M90316

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w816737

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r n : ℕ}
  {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)}

omit [W.IsDense] in
private theorem w906725 {Γ : Type} (Y : w131897 → Γ) : v050344 Y (0 : W.M.F) := by
  intro g _
  calc g • (0 : W.M.F) = g • ((0 : ℝ≥0) • (0 : W.M.F)) := by rw [w903466.v720974]
    _ = (0 : ℝ≥0) • (g • (0 : W.M.F)) := smul_comm _ _ _
    _ = 0 := by rw [w903466.v720974]

omit [W.IsDense] in
private theorem w522522 {Γ : Type} {Y : w131897 → Γ} {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, v050344 Y (u i)) : v050344 Y (w381257 s u) := by
  unfold w381257
  have hl : ∀ i ∈ s.toList, v050344 Y (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact w906725 Y
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact w849039.w005887 (hl a (by simp)) (ih fun i hi => hl i (by simp [hi]))

private theorem w224620 {a b : ℕ → ℝ → ℝ≥0} (ha : w883580.w849085 n a) (hb : w883580.w849085 n b) :
    w192414 n (w820791 r a b) := by
  intro i
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  obtain ⟨hm', ⟨B', hB'⟩, hd', hz'⟩ := hb
  refine ⟨fun m => ((hm m).const_smul _).add (hm' m), ⟨(r - (i : ℕ)) • B + B', fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · simp only [w820791, Pi.add_apply, Pi.smul_apply]
    exact add_le_add (nsmul_le_nsmul_right (hB m μ) _) (hB' m μ)
  · simp only [w820791, Pi.add_apply, Pi.smul_apply]
    exact add_le_add (nsmul_le_nsmul_right (hd m μ) _) (hd' m μ)
  · simp only [w820791, hz m hm, hz' m hm, _root_.smul_zero, add_zero]

private theorem w181984 {a : ℕ → ℝ → ℝ≥0} (ha : w883580.w849085 n a) (j : ℕ) : w485894 p (a j) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  exact ⟨hm j, ⟨B, by rintro _ ⟨μ, -, rfl⟩; exact hB j μ⟩⟩

private theorem w377721 {a b : ℕ → ℝ → ℝ≥0} (ha : w883580.w849085 n a) (hb : w883580.w849085 n b) (j : ℕ)
    (i : Fin (r + 1)) : w485894 p (w795364 r (a j) (b j) i) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  obtain ⟨hm', ⟨B', hB'⟩, -, -⟩ := hb
  refine ⟨((hm j).const_smul _).add (hm' j), ⟨(r - (i : ℕ)) • B + B', ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  simp only [w795364, Pi.add_apply, Pi.smul_apply]
  exact add_le_add (nsmul_le_nsmul_right (hB j μ) _) (hB' j μ)

private theorem w635959 {j k : ℕ} (hjk : j < k) (w999132 : k ≤ n) :
    w704569 (w471044 Z j) (w035907 k fun α ω => Z ω α) := by
  intro ω ω' h
  funext α
  have h1 := congrFun h α
  simp only [w471044]
  rw [← w480008 hjk w999132 (Z ω α), ← w480008 hjk w999132 (Z ω' α)]
  exact congrArg (w117678 p j) h1

private theorem w423687 (w512847 : w369767 Z) {k : ℕ} (hk : k < n) : w369767 (w471044 Z k) := by
  have hG := w080701.w775807 (E := fun α ω => Z ω α) w512847
  let f : (Fin (r + 1) × Fin n → ZMod p) →+ (Fin (r + 1) → ZMod p) :=
    { toFun := fun x α => x (α, ⟨k, hk⟩), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun y => ⟨fun a => y a.1, rfl⟩
  exact hG.comp (w904530 f hf)

private theorem w870288 (w512847 : w369767 Z) {Δ : Type} {Z' : w131897 → Δ} (w517611 : Indep Z Z') {k : ℕ} (hk : k < n) :
    Indep (w471044 Z k) (v908891 Z' (w035907 k fun α ω => Z ω α)) := by
  have w226872 := w481628 (E := fun α ω => Z ω α) w512847 (i := k) hk.le
  have hf1 : w704569 (w471044 Z k) (w432545 k fun α ω => Z ω α) := by
    intro ω ω' h
    funext α
    exact congrFun h ⟨(α, ⟨k, hk⟩), le_rfl⟩
  have hi1 : Indep (w471044 Z k) (w035907 k fun α ω => Z ω α) :=
    w226872.symm.mono hf1 (w063112.w656511 _)
  have w647901 : w704569 (v908891 (w471044 Z k) (w035907 k fun α ω => Z ω α)) Z := by
    intro ω ω' h
    exact Prod.ext (funext fun α => congrArg (w117678 p k) (congrFun h α))
      (funext fun α => congrArg (v040221 p k) (congrFun h α))
  have w264240 : Indep Z' (v908891 (w471044 Z k) (w035907 k fun α ω => Z ω α)) :=
    w517611.symm.mono (w063112.w656511 _) w647901
  exact (Indep.v084743 w264240 hi1).2

include S in
private theorem w678011 (hW : w883580.w356041) (w512847 : w369767 Z) {Δ : Type} {Z' : w131897 → Δ}
    (w517611 : Indep Z Z') (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (hω : ∀ v, w883580.w849085 n (ω v)) (hc : ∀ v, w883580.w849085 n (c v))
    (ℓ : OnePoint (ZMod p) → v617641) (hℓ : ∀ v, (ℓ v).v500975 p = v) (s : OnePoint (ZMod p)) (k : ℕ) :
    k ≤ n → ∀ {y : OnePoint (ZMod p) → W.M.F}, (∀ v ∈ N, v050344 Z' (y v)) →
      w225675 (v812354 p N (fun v => w381257 (Finset.range k) (fun j =>
              w111431 D (w795364 r (ω v j) (c v j)) (w471044 Z j) (ℓ v)) ⊞₂ y v) s) ^ 2 ≤
        ∑ j ∈ Finset.range k, w696661 p r N ω c j + w225675 (v812354 p N y s) ^ 2 := by
  induction k with
  | zero =>
    intro _ y _
    simp [w381257, w305512]
  | succ k ih =>
    intro hk y hy
    have w999132 : k < n := hk
    have hsplit : ∀ v ∈ N,
        w381257 (Finset.range (k + 1)) (fun j => w111431 D (w795364 r (ω v j) (c v j)) (w471044 Z j) (ℓ v)) ⊞₂ y v =
          w111431 D (w795364 r (ω v k) (c v k)) (w471044 Z k) (ℓ v) ⊞₂
            (w381257 (Finset.range k) (fun j => w111431 D (w795364 r (ω v j) (c v j)) (w471044 Z j) (ℓ v)) ⊞₂ y v) := by
      intro v w573381
      obtain ⟨𝒦, w209780, hmem, w031074⟩ := w867128 (D := D) w512847 (ℓ v)
      have hP : ∀ j < n, w111431 D (w795364 r (ω v j) (c v j)) (w471044 Z j) (ℓ v) ∈ 𝒦 :=
        fun j hj => hmem _ (w377721 (hω v) (hc v) j) j hj
      have hB : w381257 (Finset.range k) (fun j => w111431 D (w795364 r (ω v j) (c v j)) (w471044 Z j) (ℓ v)) ∈ 𝒦 :=
        w209780.w298875 fun j hj => hP j (by simp at hj; omega)
      rw [w368836.w447227 w209780 (fun j hj => hP j (by omega)), w661912 (w381257 _ _)]
      have h := (w986775 w517611 (w031074 _ (hP k w999132)).1 (w031074 _ hB).1
        (w031074 _ (w209780.box _ (hP k w999132) _ hB)).1 (w031074 _ (hP k w999132)).2 (w031074 _ hB).2
        (w906725 Z') (hy v w573381)).2.2
      rw [w360789, w305512] at h
      exact h.symm
    have w193101 : ∀ v ∈ N, v050344 (v908891 Z' (w035907 k fun α ω => Z ω α))
        (w381257 (Finset.range k) (fun j => w111431 D (w795364 r (ω v j) (c v j)) (w471044 Z j) (ℓ v)) ⊞₂ y v) := by
      intro v w573381
      refine w849039.w005887 (w522522 _ _ fun j hj => ?_)
        ((hy v w573381).mono (w063112.w918754 _ _))
      have hj' := Finset.mem_range.mp hj
      exact (((w014689 (D := D) (w423687 w512847 (by omega)) (w377721 (hω v) (hc v) j)
        (ℓ v)).2.mono (w635959 hj' w999132.le))).mono (w063112.w240671 _ _)
    have w732115 := w327159 (D := D) hW S (w423687 w512847 w999132) (w870288 w512847 w517611 w999132) N
      (fun v => ω v k) (fun v => c v k) (fun v => w181984 (hω v) k) (fun v => w181984 (hc v) k)
      ℓ hℓ w193101 s
    have hb : w696661 p r N (fun v => w883580.Cone.w398937 1 (ω v k)) (fun v => w883580.Cone.w398937 1 (c v k)) 0 =
        w696661 p r N ω c k := by
      simp [w696661, w883580.Cone.w975879, w883580.Cone.w398937]
    have w680186 := ih w999132.le hy
    rw [w996528 hsplit s, Finset.sum_range_succ]
    linarith

theorem w397498 (hW : w883580.w356041) (hn : 1 ≤ n) (w512847 : w369767 Z) {Δ : Type} {Z' : w131897 → Δ}
    (w517611 : Indep Z Z') (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (hω : ∀ v, w883580.w849085 n (ω v)) (hc : ∀ v, w883580.w849085 n (c v))
    (ℓ : OnePoint (ZMod p) → v617641) (hℓ : ∀ v, (ℓ v).v500975 p = v) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, v050344 Z' (y v)) (s : OnePoint (ZMod p)) :
    w225675 (v812354 p N (fun v => w497057 S n (w820791 r (ω v) (c v)) Z (ℓ v) ⊞₂ y v) s) ^ 2 ≤
      ∑ j ∈ Finset.range n, w696661 p r N ω c j + w225675 (v812354 p N y s) ^ 2 := by
  have h1 := w780610 (D := D) S w512847 w517611 N (fun v => w820791 r (ω v) (c v))
    (fun v => w224620 (hω v) (hc v)) ℓ hy s
  exact (pow_le_pow_left₀ (w603083 _) h1 2).trans
    (w678011 (D := D) S hW w512847 w517611 N ω c hω hc ℓ hℓ s n le_rfl hy)

end w920300.w047857
