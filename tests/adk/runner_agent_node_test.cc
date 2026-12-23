// Unit uc77548bb9c, module RunnerAgentNode (runner/agent_node.go).
#include <memory>
#include <string>
#include <vector>
#include "moonds/adk/runner/runner_uc77.h"
#include "check.h"
using namespace moonds::adk;using namespace moonds::adk::runner;
int main(){
  CHECK(!InputToUserContent(nullptr));
  CHECK(!InputToUserContent(std::string("")));
  auto s=InputToUserContent(std::string("hello"));CHECK(s&&s->role=="user"&&s->parts.size()==1&&s->parts[0]=="hello");
  auto c=std::make_shared<moonds::genai::Content>(moonds::genai::Content{"model",{"x"}});CHECK(InputToUserContent(c)==c);
  std::vector<std::shared_ptr<Event>>es;
  std::vector<moonds::genai::FunctionResponse>frs={{"call-1","fn","r"}};
  CHECK(AnsweredInterrupts(es,frs).empty());
  CounterUuidSource ids;auto ev=NewEvent(ids,DefaultClock(),"inv");ev->LongRunningToolIDs={"call-1"};
  std::vector<std::shared_ptr<Event>>sess={ev};
  CHECK(AnsweredInterrupts(sess,{}).empty());
  auto res=AnsweredInterrupts(sess,frs);CHECK(res.size()==1&&res[0]=="call-1");
  CHECK(AnsweredInterrupts(sess,{{"call-99","fn","r"}}).empty());
  CHECK(AnsweredInterrupts(sess,{{"","fn","r"}}).empty());
  CHECK(!res.empty());
  CHECK_EXIT("adk_runner_agent_node_test");
}
