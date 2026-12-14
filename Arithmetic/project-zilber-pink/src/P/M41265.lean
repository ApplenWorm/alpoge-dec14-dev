module

public import P.M00860

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784
variable {A B A' B' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] (F : Flat)

theorem w930260.w240276 (a : w930260) (c : ℝ) (x) : (a.up c).v764731 x = a.v764731 x + c := by
  exact (add_assoc _ _ _).symm

theorem w930260.w671985.up {a b : w930260} (h : a.w671985 b) (c : ℝ) : (a.up c).w671985 (b.up c) :=
  Relation.ReflTransGen.lift (fun a : w930260 => a.up c)
    (fun _ _ ⟨S, hT, hw⟩ => ⟨S, hT, fun x x' h0 hz => by
      rw [w930260.w240276, w930260.w240276]; linarith [hw x x' h0 hz]⟩) _ _ h

theorem w930260.w305562 (G : ℝ) (a : w930260) (wt : ∀ v, a.X v → ℝ) (w579066 : ℝ)
    (h : ∀ x, (a.w511638 a.y wt w579066).v764731 x = a.v764731 x) : (a.w511638 a.y wt w579066).ex F G = a.ex F G :=
  w380113 F G
    (w671985.w071958 id (fun _ => rfl) (fun _ _ => 1) (fun _ x => x) (fun _ => by simp [w511638])
      fun x _ => (h x).le)
    (w671985.w071958 id (fun _ => rfl) (fun _ _ => 1) (fun _ x => x) (fun _ => by simp [w511638])
      fun x _ => (h x).ge)

theorem w930260.w189544 (G : ℝ) (a : w930260) (c : v297605) : (a.shift c).ex F G = a.ex F G := by
  show (if a.T = 0 then _ else _) = _; unfold ex; split_ifs with h; rfl; rw [w006697 F a h]

theorem w930260.w142602 {F F' : Flat} (h : w012116 F F') (G : ℝ) (a : w930260) :
    a.ex F' G = a.v388146.ex F G := by
  unfold ex; show _ = if a.T = 0 then _ else _; split_ifs; rfl; rw [w260405 h a]

theorem w930260.w045268 (G : ℝ) {a : w930260} (h : a.T = 0) : a.ex F G = 0 :=
  w920610 F G h

def v879065.shift (e : v879065 A) (p : v297605) : v879065 A := { e with d := fun l => e.d l + p }

omit [Fintype A] in
theorem v879065.Loc.shift {e e' : v879065 A} (h : e.Loc e') (p : v297605) : (e.shift p).Loc (e'.shift p) := by
  obtain ⟨K, hK, hT, hw⟩ := h
  exact ⟨K, w948785 hK (· + p) id id (fun v _ _ h => h v rfl) (fun v _ _ h => h v rfl), hT, hw⟩

theorem w008458 (s : ℝ) (t : v879065 B) (u : v879065 A) (k : B → A → ℚ) (z) :
    (v796793 s t u k).v764731 z = t.v764731 (fun l => z (.inl l)) + u.v764731 fun l => z (.inr l) :=
  v879065.w974871 t u z

private theorem w195494 (s : ℝ) (t : v879065 B) (u : v879065 A) (k : B → A → ℚ) (z) :
    (v796793 s t u k).T z =
      (((t.shift !₂[0, s]).mul u).v957874 fun _ : Unit => Function.uncurry k).T () z := by
  simp only [v796793, v879065.v957874, v879065.mul, v879065.shift, Fintype.sum_prod_type, Function.uncurry_apply_pair,
    mul_assoc]

theorem w986831 {s : ℝ} {t t' : v879065 B} {u u' : v879065 A} (h : t.Loc t') (h' : u.Loc u')
    (k : B → A → ℚ) : (v796793 s t u k).v155653 (v796793 s t' u' k) := by
  obtain ⟨K, hK, hT, hw⟩ := ((h.shift !₂[0, s]).mul h').v957874 fun _ : Unit => Function.uncurry k
  exact w930260.w025644 hK (fun x => by simp only [w195494]; exact hT () x)
    fun x x' h0 => hw () x x' (by simpa only [w195494] using h0)

theorem w167854 {s : ℝ} {t t' : v879065 B} {u u' : v879065 A} (h : t.w671985 t') (h' : u.w671985 u')
    (k : B → A → ℚ) : (v796793 s t u k).w671985 (v796793 s t' u' k) :=
  (Relation.ReflTransGen.lift (v796793 s · u k)
    (fun _ _ hs => w986831 (v879065.w371529.1 hs).2 (.v419109 u) k) _ _ h).trans
  (Relation.ReflTransGen.lift (v796793 s t' · k)
    (fun _ _ hs => w986831 (.v419109 t') (v879065.w371529.1 hs).2 k) _ _ h')

theorem w634353 (s : ℝ) (t : v879065 B) (u : v879065 A) (φ : B' → B) (ψ : A' → A)
    {k' : B' → A' → ℚ} {k : B → A → ℚ}
    (h : ∀ f : B → A → ℚ, ∑ β, ∑ α, k' β α * f (φ β) (ψ α) = ∑ β, ∑ α, k β α * f β α) :
    v796793 s (t.v663963 φ) (u.v663963 ψ) k' = v796793 s t u k := by
  show (v796793 s t u k).w488279 _ = (v796793 s t u k).w488279 (v796793 s t u k).T
  congr 1; funext z
  simpa only [v796793, v879065.v663963, mul_assoc] using
    h fun β α => t.T β (fun l => z (.inl l)) * u.T α fun l => z (.inr l)

theorem w623743 (s : ℝ) (t : v879065 B) (u : v879065 A) (k : B → A → ℚ) :
    v796793 s t u k = v796793 s t (u.v957874 k) fun β β' => w344779 (β = β') := by
  show (v796793 s t u k).w488279 (v796793 s t u k).T = (v796793 s t u k).w488279 _
  congr 1; funext z
  simp only [v796793, v879065.v957874, mul_assoc, w902014]
  simp only [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem w213128 {s : ℝ} (t : v879065 B) {u : v879065 A} {u' : v879065 A'} {k : B → A → ℚ}
    {k' : B → A' → ℚ} (h : (u.v957874 k).Loc (u'.v957874 k')) : (v796793 s t u k).v155653 (v796793 s t u' k') := by
  rw [w623743 s t u k, w623743 s t u' k']; exact w986831 (.v419109 t) h _

theorem w376915 (s : ℝ) (t : v879065 B) (u : v879065 A) (k : B → A → ℚ) (c c' : ℝ) :
    v796793 s (t.up c) (u.up c') k = (v796793 s t u k).up (c + c') := by
  simp only [v796793, v879065.up, w930260.up]; congr 1; ring

theorem w039487 (s : ℝ) (t : v879065 B) (u : v879065 A) (c : ℚ) (k : B → A → ℚ) :
    (v796793 s t u fun β α => c * k β α).w671985 (v796793 s t u k) :=
  w930260.v155653.w373349 <| w213128 t <| v879065.Loc.w757327 id (fun l _ _ hx => hx l rfl) (fun _ => c)
    (w618816 c) (fun _ _ => by simp only [v879065.v957874, Finset.mul_sum, mul_assoc, id])
    fun _ _ _ => le_rfl

private theorem w217479 (s : ℝ) (t : v879065 B) (u : v879065 A) (k : B → A → ℚ) (p q : v297605)
    (h : !₂[0, s] + p = q) (h' : p = !₂[0, -s] + q) :
    ((v796793 s t u k).shift p).w671985 ((v796793 (-s) u t fun α β => k β α).shift q) := by
  refine w930260.w671985.w071958 Sum.swap (fun v => ?_) (fun _ _ => 1)
    (fun | .inl _, x => x | .inr _, x => x) (fun z => ?_) fun z _ => ?_
  · rcases v with l | l
    · simp [w930260.shift, w930260.w511638, v796793, h', add_assoc]
    · simp [w930260.shift, w930260.w511638, v796793, ← h, add_assoc]
  · rw [prod_const_one, one_mul]; dsimp only [w930260.shift, w930260.w511638, v796793, Sum.swap_inl, Sum.swap_inr]
    rw [Finset.sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · refine le_of_eq (Eq.trans ?_ (w008458 (-s) u t (fun α β => k β α) _).symm)
    exact (w008458 s t u k z).trans (add_comm _ _)

theorem w821707 (G s : ℝ) (t : v879065 B) (u : v879065 A) (k : B → A → ℚ) :
    (v796793 s t u k).ex F G = (v796793 (-s) u t fun α β => k β α).ex F G := by
  have h₁ := w217479 s t u k 0 !₂[0, s] (by simp) (by ext i; fin_cases i <;> simp)
  have h₂ := w217479 (-s) u t (fun α β => k β α) !₂[0, s] 0
    (by ext i; fin_cases i <;> simp) (by simp)
  rw [neg_neg] at h₂
  rw [← w930260.w189544 F G (v796793 s t u k) 0,
    ← w930260.w189544 F G (v796793 (-s) u t fun α β => k β α) !₂[0, s]]
  exact w930260.w380113 F G h₁ h₂

theorem w594142 (s : ℝ) (t : v879065 B) (u : v879065 A) (k : B → A → ℚ) :
    (v796793 s t u k).v388146 = v796793 (-s) t.v388146 u.v388146 k := by
  simp only [w930260.v388146, w930260.w511638, v796793, v879065.v388146]; congr 1; funext v
  rcases v with l | l <;> simp [w375664]
  ext i; fin_cases i <;> simp [add_comm]

end w357961.v174784
