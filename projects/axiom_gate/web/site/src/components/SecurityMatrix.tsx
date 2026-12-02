import { HONEST_NON_GOALS, SECURITY_MATRIX_ROWS } from "../data/siteData";

export function SecurityMatrix() {
  return (
    <section id="comparison" className="chalk-section reveal-section">
      <h2 className="section-heading section-heading--light">
        Why proof-carrying boundaries beat prompts, Docker, and Python wrappers
      </h2>
      <p className="section-intro section-intro--light">
        System prompts are suggestions, containers are heavy and expose mounted
        secrets, and unaudited host wrappers share process memory with tool
        code. AXIOM Gate enforces signed policies, Wasm sandboxing, and
        host-pinned bounds fail-closed before a host socket or file opens.
      </p>

      <div className="chalk-table-wrap">
        <table className="chalk-table">
          <thead>
            <tr>
              <th scope="col">Security property</th>
              <th scope="col">System prompting</th>
              <th scope="col">Docker containers</th>
              <th scope="col">Python / Node guardrails</th>
              <th scope="col" className="col-axiom">
                AXIOM Gate
              </th>
            </tr>
          </thead>
          <tbody>
            {SECURITY_MATRIX_ROWS.map((row) => (
              <tr key={row.criterion}>
                <th scope="row">{row.criterion}</th>
                <td className={`cell-${row.prompting.level}`}>
                  {row.prompting.text}
                </td>
                <td className={`cell-${row.docker.level}`}>
                  {row.docker.text}
                </td>
                <td className={`cell-${row.pythonGuards.level}`}>
                  {row.pythonGuards.text}
                </td>
                <td className={`col-axiom cell-${row.axiomGate.level}`}>
                  {row.axiomGate.text}
                </td>
              </tr>
            ))}
          </tbody>
        </table>
      </div>

      <div
        id="non-goals"
        className="non-goals-block"
        aria-label="What AXIOM Gate does not protect against"
      >
        <h3 className="chalk-subheading">
          What AXIOM Gate does not protect against
        </h3>
        <p className="section-intro section-intro--light">
          Honest security engineering starts with an explicit threat model.
          These out-of-scope boundaries mirror our public{" "}
          <a
            href="https://github.com/Impius-Lab/axiom-gate/blob/main/SECURITY.md"
            target="_blank"
            rel="noopener noreferrer"
          >
            SECURITY.md
          </a>{" "}
          and{" "}
          <a href="/.well-known/security.txt">
            RFC 9116 <code>security.txt</code>
          </a>
          .
        </p>

        <div className="chalk-table-wrap">
          <table className="chalk-table">
            <thead>
              <tr>
                <th scope="col">Out-of-scope boundary</th>
                <th scope="col">Why AXIOM Gate cannot prevent it alone</th>
                <th scope="col">Recommended defense-in-depth</th>
              </tr>
            </thead>
            <tbody>
              {HONEST_NON_GOALS.map((item) => (
                <tr key={item.id}>
                  <th scope="row">{item.boundary}</th>
                  <td>{item.whatItMeans}</td>
                  <td>{item.mitigation}</td>
                </tr>
              ))}
            </tbody>
          </table>
        </div>
      </div>
    </section>
  );
}
