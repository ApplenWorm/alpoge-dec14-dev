module
public import P.M44625
import P.M52599

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w504676

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400 w920300.v307400.w567058

variable {w : w883580.w178017}

section Blocks

variable {Pl w776805 σ : Type}

def w683382 (e : w561867 Pl w776805 σ) (α : σ) : Pl ⊕ w776805 :=
  match e.symm α with
  | .inl (π, _) => .inl π
  | .inr i => .inr i

theorem w186534 (e : w561867 Pl w776805 σ) (π : Pl) (i : Fin 2) : w683382 e (e (.inl (π, i))) = .inl π := by
  simp [w683382]

theorem w519072 (e : w561867 Pl w776805 σ) (j : w776805) : w683382 e (e (.inr j)) = .inr j := by
  simp [w683382]

theorem w530235 (e : w561867 Pl w776805 σ) (α : σ) (π : Pl) :
    w683382 e α = .inl π ↔ α = e.up π ∨ α = e.lo π := by
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π', i⟩ | j
  · rw [w186534]
    simp only [Sum.inl.injEq, w561867.up, w561867.lo, e.injective.eq_iff, Prod.mk.injEq]
    fin_cases i <;> simp
  · rw [w519072]
    simp [w561867.up, w561867.lo, e.injective.eq_iff]

theorem w340213 (e : w561867 Pl w776805 σ) (α : σ) (j : w776805) : w683382 e α = .inr j ↔ α = e (.inr j) := by
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π', i⟩ | j'
  · rw [w186534]
    simp [e.injective.eq_iff]
  · rw [w519072]
    simp [e.injective.eq_iff]

theorem w462964 (e : w561867 Pl w776805 σ) (π : Pl) : e.up π ≠ e.lo π := by
  intro h
  have := e.injective h
  simp at this

theorem w807383 (e : w561867 Pl w776805 σ) (π : Pl) : ¬ e.w907039 (e.lo π) := by
  rintro ⟨π', h⟩
  have := e.injective h
  simp at this

theorem w591941 (e : w561867 Pl w776805 σ) (j : w776805) : ¬ e.w907039 (e (.inr j)) := by
  rintro ⟨π', h⟩
  have := e.injective h
  simp at this

theorem w584604 (e : w561867 Pl w776805 σ) {Q : σ → ℕ} (u : ℤ) (X X' : Box Q) (α : σ)
    (h : ∀ β, w683382 e β = w683382 e α → X β = X' β) : e.w381272 u X α = e.w381272 u X' α := by
  by_cases w974735 : e.w907039 α
  · obtain ⟨π, rfl⟩ := w974735
    have hlo : w683382 e (e.lo π) = w683382 e (e.up π) := by
      rw [w561867.up, w561867.lo, w186534, w186534]
    rw [e.w449472, e.w449472, h (e.up π) rfl, h (e.lo π) hlo]
  · rw [e.w034583 u X α w974735, e.w034583 u X' α w974735]
    exact h α rfl

end Blocks

section w326355

variable {Pl w776805 σ : Type}

def w036964 (e : w561867 Pl w776805 σ) (Q : σ → ℕ) : Pl ⊕ w776805 → Type
  | .inl π => Box fun i : Fin 2 => Q (w109165 e π i)
  | .inr j => ZMod (Q (e (.inr j)))

instance w540692 (e : w561867 Pl w776805 σ) (Q : σ → ℕ) [∀ α, NeZero (Q α)] :
    ∀ x, Fintype (w036964 e Q x)
  | .inl π => (inferInstance : Fintype (Box fun i : Fin 2 => Q (w109165 e π i)))
  | .inr j => (inferInstance : Fintype (ZMod (Q (e (.inr j)))))

def w154686 (e : w561867 Pl w776805 σ) (Q : σ → ℕ) (X : Box Q) : ∀ x, w036964 e Q x
  | .inl π => fun i => X (w109165 e π i)
  | .inr j => X (e (.inr j))

def unblock (e : w561867 Pl w776805 σ) (Q : σ → ℕ) (Y : ∀ x, w036964 e Q x) :
    ∀ y : (Pl × Fin 2) ⊕ w776805, ZMod (Q (e y))
  | .inl (π, i) => Y (.inl π) i
  | .inr j => Y (.inr j)

def w495391 (e : w561867 Pl w776805 σ) (Q : σ → ℕ) : Box Q ≃ ∀ x, w036964 e Q x where
  toFun := w154686 e Q
  invFun Y := Equiv.piCongrLeft (fun α => ZMod (Q α)) e (unblock e Q Y)
  left_inv X := by
    funext α
    obtain ⟨y, rfl⟩ := e.surjective α
    show (Equiv.piCongrLeft (fun α => ZMod (Q α)) e (unblock e Q (w154686 e Q X))) (e y) = X (e y)
    rw [Equiv.piCongrLeft_apply_apply]
    rcases y with ⟨π, i⟩ | j <;> rfl
  right_inv Y := by
    funext x
    rcases x with π | j
    · funext i
      show (Equiv.piCongrLeft (fun α => ZMod (Q α)) e (unblock e Q Y)) (e (.inl (π, i))) = _
      rw [Equiv.piCongrLeft_apply_apply]
      rfl
    · show (Equiv.piCongrLeft (fun α => ZMod (Q α)) e (unblock e Q Y)) (e (.inr j)) = _
      rw [Equiv.piCongrLeft_apply_apply]
      rfl

theorem w278959 (e : w561867 Pl w776805 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] [Fintype σ] [DecidableEq σ]
    [Fintype Pl] [Fintype w776805] [DecidableEq Pl] [DecidableEq w776805] {X : w131897 → Box Q} (hX : w369767 X) : w369767 fun o => w154686 e Q (X o) :=
  v477383.w723595 (v477383.w546029 (w495391 e Q)) X hX

def w083401 (e : w561867 Pl w776805 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] (J : ∀ α, w889322 w (ZMod (Q α))) (u : ℤ) :
    ∀ x, w889322 w (w036964 e Q x)
  | .inl π => w479061 w581582 (fun i => J (w109165 e π i)) u
  | .inr j => J (e (.inr j))

end w326355

section w395299

variable {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [DecidableEq Pl] [DecidableEq w776805] [Fintype σ]
  [DecidableEq σ]

theorem w696453 (e : w561867 Pl w776805 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] (J : ∀ α, w889322 w (ZMod (Q α))) (u : ℤ)
    (X : w131897 → Box Q) (hX : w369767 X) :
    (w479061 e J u).Y X = (w889322.v361912 (w083401 e J u)).Y (fun o => w154686 e Q (X o)) := by
  set p : σ → w.A.M.F := fun α => (J α).Y (fun o => e.w381272 u (X o) α) with hp
  have hU : ∀ α, w369767 (fun o => e.w381272 u (X o) α) := fun α =>
    (w834876.mp (v477383.w723595 (e.w259327 u) X hX)).1 α
  have hL : (w479061 e J u).Y X = w473002 (Finset.univ : Finset σ).toList p := rfl
  have hR : (w889322.v361912 (w083401 e J u)).Y (fun o => w154686 e Q (X o)) =
      w473002 (Finset.univ : Finset (Pl ⊕ w776805)).toList
        (fun k => (w083401 e J u k).Y (fun o => w154686 e Q (X o) k)) := rfl
  have hind : ∀ k, Indep (fun o (β : {β // w683382 e β = k}) => X o β) (fun o (β : {β // ¬ w683382 e β = k}) => X o β) :=
    fun k => w369767.v255836 (v477383.w723595
      (v477383.w546029 (Equiv.piEquivPiSubtypeProd (fun β => w683382 e β = k) fun α => ZMod (Q α))) X hX)
  have hm : ∀ α, (p α).v463997 = 0 := fun α => (J α).mean _ (hU α)
  have w660186 : ∀ k α, w683382 e α = k → v050344 (fun o (β : {β // w683382 e β = k}) => X o β) (p α) := fun k α hk =>
    v050344.mono ((J α).fix _ (hU α)) fun ω ω' h =>
      w584604 e u (X ω) (X ω') α fun β hβ => congrFun h ⟨β, hβ.trans hk⟩
  have hout : ∀ k α, w683382 e α ≠ k → v050344 (fun o (β : {β // ¬ w683382 e β = k}) => X o β) (p α) := fun k α hk =>
    v050344.mono ((J α).fix _ (hU α)) fun ω ω' h =>
      w584604 e u (X ω) (X ω') α fun β hβ => congrFun h ⟨β, by rw [hβ]; exact hk⟩
  rw [hL, hR, w107544 p (w683382 e) _ _ hind hm w660186 hout _ (Finset.nodup_toList _) _
    (fun i _ => Finset.mem_toList.mpr (Finset.mem_univ _))]
  apply w351062
  intro k _
  have hnd : ((Finset.univ : Finset σ).toList.filter fun i => decide (w683382 e i = k)).Nodup :=
    (Finset.nodup_toList _).filter _
  rcases k with π | j
  · rw [w713953 hnd (w462964 e π) (fun i => by simp [w530235]) p]
    show _ = w381257 Finset.univ (fun i : Fin 2 => (J (w109165 e π i)).Y
      (fun o => w581582.w381272 u (fun i => X o (w109165 e π i)) i))
    rw [w441121]
    congr 1
    · show (J (e.up π)).Y _ = (J (e.up π)).Y _
      congr 1
      funext o
      have h1 := w581582.w449472 u (fun i => X o (w109165 e π i)) ()
      rw [e.w449472]
      exact h1.symm
    · show (J (e.lo π)).Y _ = (J (e.lo π)).Y _
      congr 1
      funext o
      have h1 := w581582.w034583 u (fun i => X o (w109165 e π i)) 1 (by
        rintro ⟨x, h⟩
        cases x
        have h0 : (w581582.up () : Fin 2) = 0 := rfl
        rw [h0] at h
        exact absurd h (by decide))
      rw [e.w034583 u (X o) _ (w807383 e π)]
      exact h1.symm
  · rw [w080499 hnd (a := e (.inr j)) (fun i => by simp [w340213]) p]
    show (J (e (.inr j))).Y _ = (J (e (.inr j))).Y _
    congr 1
    funext o
    exact e.w034583 u (X o) _ (w591941 e j)

theorem w221846 (e : w561867 Pl w776805 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] (J : ∀ α, w889322 w (ZMod (Q α)))
    {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ) (X : w131897 → Box Q)
    (hX : w369767 X) :
    (v477383.w482450 hν pt t R fun v => w479061 e J (ν v)).Y X =
      (v477383.w482450 hν pt t R fun v => w889322.v361912 (w083401 e J (ν v))).Y (fun o => w154686 e Q (X o)) := by
  show v477383.w358466 hν pt t R _ X = v477383.w358466 hν pt t R _ _
  unfold v477383.w358466 v477383.w143472
  simp only [w696453 e J _ X hX]

end w395299

section Range

theorem w964285 {L : Type} [w694147 L] {x : w560912 L} {R R'' : ℝ} (hx : w032032 x R) (hR : R ≤ R'') :
    w032032 x R'' := by
  refine ⟨eq_top_iff.mpr ?_, fun a ha => hx.2 a (by linarith)⟩
  rw [← hx.1]
  exact x.anti (by linarith)

theorem w424421 {L : Type} [w694147 L] {x y : w560912 L} {R R' : ℝ} (hx : w032032 x R) (hy : w032032 y R') :
    w032032 (x ⊞₂ y) (R + R') := by
  refine ⟨?_, ?_⟩
  · rw [w560912.w823686]
    refine eq_top_iff.mpr (le_iInf₂ fun c' hc' => ?_)
    refine le_trans ?_ (le_iSup _ (-R))
    rw [hx.1, top_inf_eq]
    have hc : c' - -R ≤ -R' := by
      simp only [Set.mem_Iio] at hc'
      linarith
    have h1 : y.step (-R') ≤ y.step (c' - -R) := y.anti hc
    rw [hy.1] at h1
    exact h1
  · intro a ha
    rw [w560912.w823686]
    refine eq_bot_iff.mpr ((iInf₂_le ((R + R' + a) / 2) (by simp only [Set.mem_Iio]; linarith)).trans ?_)
    refine iSup_le fun b => ?_
    by_cases hb : R < b
    · rw [hx.2 b hb, bot_inf_eq]
    · rw [not_lt] at hb
      rw [hy.2 _ (by linarith), inf_bot_eq]

end Range

section w199009

theorem w442271 {sc : w816080} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.w514595 sc q a) {ρ : ℝ}
    (hρ : sc.G ≤ ρ) : v477383.w790130 J.tow223076.tow889322 ρ (2 * sc.e) := by
  intro Y hY
  obtain ⟨y, hy, hd⟩ := J.tow223076.approx Y hY
  exact ⟨y, w964285 hy.range hρ, hd.trans (by linarith [sc.w126749])⟩

theorem w186456 {sc : w816080} {Q : Fin 2 → ℕ} [∀ i, NeZero (Q i)] {a : Fin 2 → ℕ → ℝ → ℝ≥0}
    (J : ∀ i, w.w514595 sc (Q i) (a i)) (u : ℤ) {ρ : ℝ} (hρ : 2 * sc.G ≤ ρ) :
    v477383.w790130 (w479061 w581582 (fun i => (J i).tow223076.tow889322) u) ρ (2 * sc.e) := by
  intro Y hY
  have hU : ∀ i, w369767 (fun o => w581582.w381272 u (Y o) i) := fun i =>
    (w834876.mp (v477383.w723595 (w581582.w259327 u) Y hY)).1 i
  choose y hy hd using fun i => (J i).tow223076.approx _ (hU i)
  refine ⟨w381257 Finset.univ y, ?_, ?_⟩
  · rw [w441121]
    exact w964285 (w424421 (hy 0).range (hy 1).range) (by linarith)
  · show dist (w381257 Finset.univ y)
      (w381257 Finset.univ fun i => (J i).tow223076.Y fun o => w581582.w381272 u (Y o) i) ≤ _
    refine (w121177 _ _ _).trans ?_
    rw [Fin.sum_univ_two]
    linarith [hd 0, hd 1]

end w199009

theorem w379596 (T : ℝ) (hT : 100 ≤ T) {c₁ c : ℕ} (hc : c₁ + 4 ≤ c) : 12 * T * (T ^ c)⁻¹ ≤ (T ^ c₁)⁻¹ := by
  have w404670 : 0 < T := by linarith
  have w462571 : T ^ (c₁ + 4) ≤ T ^ c := pow_le_pow_right₀ (by linarith) hc
  have w944431 : 100 * T ≤ T ^ 2 := by nlinarith
  have w216720 : T ^ 2 ≤ T ^ 4 := by
    rw [show T ^ 4 = T ^ 2 * T ^ 2 by ring]
    nlinarith
  have h12 : 12 * T ≤ T ^ 4 := by linarith
  have w728137 : T ^ c₁ * (12 * T) ≤ T ^ c := by
    calc T ^ c₁ * (12 * T) ≤ T ^ c₁ * T ^ 4 := by gcongr
      _ = T ^ (c₁ + 4) := by ring
      _ ≤ T ^ c := w462571
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

end w920300.w504676
