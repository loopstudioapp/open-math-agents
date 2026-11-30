import FormalConjectures.ErdosProblems.«554»


/-! The original five-cycle proof was submitted by @eitanteperman.
This argument builds on the shorter proofs by @VestigeClub, @katiem08 and @tannerbahora. -/

theorem OMA.solution : type_of% @Erdos554.multicolourGraphRamsey_one_cycleGraph_five := by
  exact IsLeast.csInf_eq ⟨fun _ => ⟨0, .of_le fun _ _ h => by simp [h.ne, Fin.eq_zero]⟩,
    fun _ h => let ⟨_, ⟨f⟩⟩ := h fun _ => 0; Fin.le_of_embedding f.toEmbedding⟩
