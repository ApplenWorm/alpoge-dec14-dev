module
public import P.M91130
public import P.M95805
public import P.M67785

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base.w265753

open w920300.Base w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.Filter w920300.v193216

theorem w126060 {σ : Type} {N N₁ : ℕ} (d : σ → ZMod N₁) :
    Function.Bijective fun a : σ → ZMod N => w961946 (Q := fun _ => N) (q := fun _ => N₁) a d := by
  refine ⟨fun a b hab => ?_, fun b => ⟨fun α => b α - ((d α).val : ZMod N), ?_⟩⟩
  · funext α
    have := congrFun hab α
    simpa [w961946] using this
  · funext α
    simp [w961946]

theorem w101127 {κ m : ℕ} {𝓔 : Finset (w536022 κ m → ℤ)} {N N₁ : ℕ} (d : w536022 κ m → ZMod N₁) :
    Function.Bijective fun x : w799124 𝓔 N => w137588 x d := by
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · simp only [w137588, Prod.mk.injEq] at hxy
    exact Prod.ext hxy.1 ((w126060 (N := N) d).1 hxy.2)
  · obtain ⟨b, hb⟩ := (w126060 (N := N) d).2 y.2
    exact ⟨(y.1, b), Prod.ext rfl hb⟩

theorem w828790 {w : w883580.w178017} {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ]
    {act : Γ → Δ → Γ} {ξ : w889322 w Γ} {y : w889322 w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (hact : ∀ d, Function.Bijective fun a => act a d) (ρ : ℝ≥0) (φ : Γ → Θ)
    (hφ : ∀ a d, φ (act a d) = φ a) : Le act (w062687 ρ φ ξ) y δ := by
  have h1 := v637389 h (w461069 (w := w) hact ρ φ (fun _ : Δ => ()) (fun _ t => t) (fun _ _ _ h => h) hφ)
  have hn : w623087 (add ξ (w062687 ρ φ (v665726 : w889322 w Γ))) (w062687 ρ φ ξ) 0 := by
    intro X _
    simp [add, w062687, v665726, w889322.w883630, w305512]
  have hn' : w623087 (add y (w062687 ρ (fun _ : Δ => ()) (v665726 : w889322 w Δ))) y 0 := by
    intro X _
    simp [add, w062687, v665726, w889322.w883630, w246748]
  simpa using w958393 (w257263 h1 hn) hn'

theorem w275537 (hH : w883580.w416668) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∀ w779472 cs : ℕ, ∃ C c : ℕ, ∀ (B x : ℝ) (w : w883580.w178017) (sc : w816080)
    (h η ε Θ : ℝ) (m κ kl w202795 N R : ℕ) [NeZero N], ∀ hS : w437033 ce C c B x sc h η ε Θ m κ kl w202795 N R,
    ∀ 𝓔 : Finset (w536022 κ m → ℤ), w604850 w779472 𝓔 N →
    ∀ (U δ e₁ S Λ e R' D o : ℝ),
      (N : ℝ) * (w779472 : ℝ) ^ m * ((κ : ℝ) * m) ^ w779472 * (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      S ≤ sc.T ^ (1 / 1000 : ℝ) → Real.log 𝓔.card + Fintype.card (w536022 κ m) * Real.log N ≤ S →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) →
      0 ≤ δ → 0 ≤ e₁ → 0 ≤ e → 0 ≤ o →
      (∀ (Q : ℕ) [NeZero Q], (∃ k : ℕ, Q = 2 ^ k) → (N : ℝ) * (w779472 : ℝ) ^ m * ((κ : ℝ) * m) ^ w779472 * (h * sc.T) ^ c ≤ Q → (3 * sc.n * Real.log sc.Y) ≤ Real.log Q → Real.log Q ≤ U →
        ∀ J : ∀ α : w536022 κ m, w.w514595 sc Q ((w891380 η m α.2).w321324 h η),
          Le (w870006 𝓔 N Q) (w889322.smul (m : ℝ≥0) (w889322.v361912 fun α => (J α).tow223076.tow889322)) (w204465 (w := w) 𝓔 N (w964453 h) R)
            (δ * Real.sqrt (Fintype.card (w536022 κ m)))) →
      (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (w779472 : ℝ) ^ m * ((κ : ℝ) * m) ^ w779472 * sc.T ^ cs ≤ N →
          ((w779472 : ℝ) / ε) ^ m * sc.T ^ cs ≤ N₁ →
          ∀ ζ : ∀ α : w536022 κ m, w551197 w sc N₁ (w715442 hS.w623496 kl kl w202795 α), (∀ α, w648824.w464626 (ζ α)) →
          Le (w137588 (𝓔 := 𝓔) (N₁ := N₁)) (w204465 (w := w) 𝓔 N (w964453 h) R) (w889322.smul (5 * m : ℝ≥0) (w889322.v361912 fun α => (ζ α).tow889322)) e₁) →
      v974137 (w204465 (w := w) 𝓔 N (w964453 h) R) S Λ e → v542217 (w204465 (w := w) 𝓔 N (w964453 h) R) R' D o →
      (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (w779472 : ℝ) ^ m * ((κ : ℝ) * m) ^ w779472 * sc.T ^ cs ≤ N →
          ((w779472 : ℝ) / ε) ^ m * sc.T ^ cs ≤ N₁ →
          ∀ ζ : ∀ α : w536022 κ m, w551197 w sc N₁ (w715442 hS.w623496 kl kl w202795 α), (∀ α, w648824.w464626 (ζ α)) →
            Le w961946 (w257361 (w := w) 𝓔 N (w964453 h) R) (w889322.v361912 fun α => (ζ α).tow889322) (e₁ + w648824.v670591 sc 9)) := by
  refine ⟨0, fun ce _ w779472 cs => ⟨0, 0, ?_⟩⟩
  intro B x w sc h η ε Θ m κ kl w202795 N R _ hS 𝓔 w317242 U δ e₁ S Λ e R' D o
    _ _ _ _ _ _ _ _ _ _ _ _ he₁ _ _ _ w974735 _ _ N₁ _ hN hN₁ ζ hζ
  have hm : (1 : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast hS.m_pos
  have hc1 : (1 : ℝ≥0) ≤ (5 * m : ℝ≥0) := le_trans hm (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hc0 : (5 * m : ℝ≥0) ≠ 0 := (lt_of_lt_of_le one_pos hc1).ne'
  haveI : Nonempty ↥𝓔 := ⟨⟨_, w317242.1.choose_spec⟩⟩
  have hU := w974735 N₁ hN hN₁ ζ hζ
  have h2 := w828790 hU (fun d => w101127 (N := N) d) (5 * m : ℝ≥0) Prod.fst
    (fun _ _ => rfl)
  have h3 := w522502 h2 (Equiv.prodComm (w536022 κ m → ZMod N) ↥𝓔)
  have h4 := w432844 (Φ := ↥𝓔) (w643525 := w961946 (Q := fun _ => N) (q := fun _ => N₁))
    (fun d => w126060 d) (fun _ _ => rfl) h3
  have h5 := w196144 h4 (5 * m : ℝ≥0)⁻¹
  have hn : w623087 (w889322.smul (5 * m : ℝ≥0)⁻¹ (w889322.smul (5 * m : ℝ≥0) (w889322.v361912 fun α => (ζ α).tow889322)))
      (w889322.v361912 fun α => (ζ α).tow889322) 0 := by
    intro X _
    show dist ((5 * m : ℝ≥0)⁻¹ • (5 * m : ℝ≥0) • (w889322.v361912 fun α => (ζ α).tow889322).Y X)
      ((w889322.v361912 fun α => (ζ α).tow889322).Y X) ≤ 0
    rw [smul_smul, inv_mul_cancel₀ hc0, one_smul, dist_self]
  have w911673 := w958393 h5 hn
  refine w879698 w911673 ?_
  have hT : 0 ≤ sc.T := le_trans (by positivity) hS.w350050.1
  have w032394 : 0 ≤ w648824.v670591 sc 9 := Real.rpow_nonneg hT _
  have hinv : (((5 * m : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast inv_le_one_of_one_le₀ hc1
  linarith [mul_le_mul_of_nonneg_right hinv he₁]

end w920300.Base.w265753
